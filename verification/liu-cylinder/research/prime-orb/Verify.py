"""Recheck archived Prime Orb records without Lean or a network connection.

The hashes bind the files to this checkout, not to an external signing key.
For a compiler run use Replay.py. Python 3.11+, standard library only.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import tarfile

ROOT = Path(__file__).resolve().parent
A, B = 'orb-arithmetic27/', 'orb-reinforce28/'
STEPS = ['refitted', 'step-ViewSum', 'step-LayoutSum', 'step-Sampling',
         'step-Numeric', 'step-Scale', 'step-Residue', 'step-Generate']
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def require(ok, *details):
    if not ok:
        raise ValueError(' '.join(str(s) for s in details))


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def relative(name):
    key = PurePosixPath(name)
    require(name and name == key.as_posix() and not key.is_absolute()
            and '..' not in key.parts and '\\' not in name and ':' not in name, 'Invalid path', name)
    return name


def hashes(name):
    out = {}
    for row in (ROOT / name).read_text(encoding='utf-8').splitlines():
        sha, key = row.split('  ', 1)
        require(key not in out and re.fullmatch('[0-9a-f]{64}', sha), 'Bad manifest', key)
        out[relative(key)] = sha
    return out


def records(keep=(), to=None):
    """Stream each member once. Never pass an archive path to extractall."""
    wanted = hashes('RECORDS.sha256')
    saved = {}
    with tarfile.open(ROOT / 'records.tar.xz', 'r|xz') as archive:
        for entry in archive:
            k = relative(entry.name)
            require(entry.isfile() and k in wanted and entry.size <= 32_000_000, 'Unexpected entry', k)
            raw = archive.extractfile(entry).read()
            require(digest(raw) == wanted.pop(k), 'Archived digest mismatch', k)
            if k in keep:
                saved[k] = raw
            if to is not None:
                p = to / k
                require(p.resolve().is_relative_to(to), 'Extraction path', k)
                p.parent.mkdir(exist_ok=True, parents=True)
                with p.open('xb') as handle:
                    handle.write(raw)
    require(not wanted, 'Missing archive entries', list(wanted)[:4])
    require(set(keep) == saved.keys(), 'Archive selection mismatch')
    return saved


def verifier(extract=None):
    direct = hashes('MANIFEST.sha256')
    packed = hashes('RECORDS.sha256')
    require(not direct.keys() & packed.keys(), 'Ambiguous record')
    for name, sha in direct.items():
        p = ROOT / name
        require(p.resolve().is_relative_to(ROOT) and p.is_file() and not p.is_symlink()
                and digest(p.read_bytes()) == sha, 'Broken release file', name)
    if extract:
        extract = extract.resolve()
        extract.mkdir(parents=True, exist_ok=False)
    keep = {k for k in packed if '/walk-' in k and k.endswith(('outside.txt', 'seeds.jsonl', 'project.txt'))}
    extra = records(keep, extract)
    inventory = {**direct, **packed}
    print(f'File integrity  {len(direct)} browsable files, {len(packed)} packed records')
    def blob(k):
        require(k in inventory, 'Untracked input', k)
        return extra[k] if k in extra else (ROOT / k).read_bytes()
    def data(k):
        return json.loads(blob(k).decode('utf-8-sig'))
    def lines(k):
        return blob(k).decode('utf-8-sig').splitlines()
    def rows(k):
        return [s.split('\t') for s in lines(k)]
    def verify_files(item):
        for name, h in item.items():
            require(inventory.get(B + name) == h, 'Seal mismatch', name)

    baseline = data(B + 'supported/sealed.json')
    verify_files(baseline['baseline'])
    original = data(B + 'supported/files.json')
    require(len(original) == baseline['local'] == 544, 'Original inventory')
    for n, rec in original.items():
        for role, filename in [('source', n+'.lean'), ('log', n+'.log'), ('receipt', '.obj/'+n+'.json')]:
            require(inventory.get(A + filename) == rec[role], 'Original input changed', n, role)
    for p in sorted(k for k in direct if k.startswith(B) and k.endswith('.receipt.json') and k.count('/') == 1):
        rec = data(p)
        stem = p.removesuffix('.receipt.json')
        require(rec['exit'] == 0 and rec['lean'] == '4.37.0' and
                all(inventory.get(stem + suffix) == rec[role].lower()
                    for suffix, role in [('.lean', 'source'), ('.log', 'log')]), 'Check receipt', p)
    rows500 = rows(B + 'removed/working-copy.tsv')[1:]
    require(len(rows500) == len({r[0] for r in rows500}) == 500, 'Interrupted sources')
    for n, old, copy, _ in rows500:
        require(old == original[n]['source'] and copy == inventory[B+'removed/source/'+n+'.lean'], 'Source copy', n)
    for key, n in [('local', 3082), ('quarantine', 2896)]:
        require(len(rows(B + 'removed/indices/' + key + '.tsv')) == n and
                f'RETAINED {key} {n} kernel-checked with zero project imports' in lines(B+'Retained.log'),
                'Retained proof record', key)
    print('Baseline  544 original inputs, 500 retained source copies, 3082 replayed survivors')
    prev = inventory[B + 'supported/sealed.json']
    parents, removed = [], set()
    for j, folder in enumerate(STEPS):
        seal = B + folder + '/sealed.json'
        obj = data(seal)
        verify_files(obj['files'])
        require(obj['parent' if j else 'baseline'] == prev, 'Broken parent link', folder)
        t = obj['totals']
        require(t['retired'] not in removed, 'Duplicate withdrawal')
        removed.add(t['retired'])
        modules = {row[0] for row in rows(B + folder + '/modules.tsv')}
        require(not removed & modules and t['producer'] in modules and len(modules) == t['modules'],
                'Replacement inventory', folder)
        key = folder.removeprefix('step-') if j else 'CenteredPrice'
        x = data(B + 'removed/' + key + '/counts.json')
        require(x['module'] == t['retired'] and
                len(rows(B+'removed/'+key+'/blocked.tsv')) - 1 == x['blocked_pending' if j else 'blocked_local'], 'Withdrawal list', key)
        prev = inventory[seal]
        parents.append(prev)
        print(f'{j+1}  {key:<14} {t["kernel_safe"]:6d} eligible declarations, {x["blocked_pending"]:4d} affected')

    for label, idx in [('Pulse', 4), ('Final', 7)]:
        directory, walk = B + 'clients-' + label + '/', B + 'walk-' + label + '/'
        seal = data(directory + 'sealed.json')
        verify_files(seal['files'])
        require(seal['parent'] == parents[idx], 'Wrong parent', label)
        t = seal['totals']
        roots = rows(directory + 'roots.tsv')[1:]
        require(len(roots) == t['client_targets'] == len(seal['roots']), 'Root count', label)
        require(t['removed'] == idx+1 and t['missing'] == 0 and set(t['axioms']) == AXIOMS,
                'Audit scope', label)
        require(inventory[directory+'graph.tsv.gz'] == inventory[walk+'graph.tsv.gz'], 'Graph mismatch', label)
        graph = gzip.decompress(blob(directory + 'graph.tsv.gz'))
        require(digest(graph) == data(directory + 'walk-comparison.json')['graph.tsv'], 'Graph digest', label)
        names, owners, edges, unsafe = [], [], [], set()
        for line in graph.decode('utf-8-sig').splitlines():
            module, name, _, skip, used, _ = line.split('\t')
            if skip == 'true':
                unsafe.add(len(names))
            names.append(name)
            owners.append(module)
            edges.append([int(k) for k in used.split(',') if k])
        ids = {name: i for i, name in enumerate(names)}
        require(len(ids) == len(names) == t['all_names'] and len(names) - len(unsafe) == t['kernel_safe'],
                'Graph totals', label)
        require(all(0 <= k < len(names) for deps in edges for k in deps), 'Invalid adjacency', label)
        modules = {r[0] for r in rows(directory+'modules.tsv')}
        withdrawn = {data(B + p + '/sealed.json')['totals']['retired'] for p in STEPS[:idx+1]}
        require(len(modules) == t['modules'] and not modules & withdrawn and set(owners) <= modules,
                'Unexpected module', label)
        def closure(roots, stop):
            seen, stack = set(), list(roots)
            while stack:
                k = stack.pop()
                if k in stop or k in seen:
                    continue
                seen.add(k)
                stack.extend(edges[k])
            return seen
        classic = {r[0] for r in rows(A+'classical/sources.tsv')}
        for n, count, tensor, oai, ports, orb, _ in roots:
            reach = closure([ids[n]], set())
            mods = {owners[k] for k in reach}
            require(len(reach) == int(count) == seal['roots'][n] and
                    sum(m.startswith('OAI.NumberTheory.Transcendence.Tensor') for m in mods) == int(tensor) and
                    sum(m.startswith('OAI.') for m in mods) == int(oai) and
                    len(mods & classic) == int(ports) and len(mods & original.keys()) == int(orb),
                    'Root closure', n)
        residents = {ids[n] for n in lines(directory+'resident.txt')}
        seen = closure([ids[n] for n in seal['roots']], residents)
        project = {names[k] for k in seen}
        require(not seen & unsafe and 'sorryAx' not in project and project == set(lines(walk+'project.txt')),
                'Different project closure', label)
        boundary = {json.loads(row)[0] for row in lines(walk+'seeds.jsonl')}
        outside = set(lines(walk+'outside.txt'))
        require(len(residents) == t['already_in_upstream'] and len(boundary) == t['boundary'] and
                boundary <= outside and len(outside) == t['external_union'] and not project & outside and
                len(project) == t['project_union'] and len(project | outside) == t['full_dependency_union'] and
                AXIOMS <= outside and 'sorryAx' not in outside, 'External coverage', label)
        log = lines(B+'Library'+label+'.log')
        require(f'EXTERNAL_UNION {len(outside)} MISSING 0 REJECTED 0' in log and
                {s.split()[-1] for s in log if s.startswith('ALLOWED_AXIOM ')} == AXIOMS, 'Library log', label)
        require({s.split()[-1] for s in lines(B+'Replay'+label+'.log') if s.startswith('CLIENT ')}
                == seal['roots'].keys(), 'Target mismatch', label)
        print(f'{label}  {len(roots)} roots, {len(project)} project and {len(outside)} recorded external names')
        del graph, ids, edges, names, owners, project, outside
    print('Archived checks passed. This verifies records and project edges. Use Replay.py for a Lean run.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--extract-to', type=Path, help='Also expand only the archived files into a new folder')
    verifier(ap.parse_args().extract_to)
