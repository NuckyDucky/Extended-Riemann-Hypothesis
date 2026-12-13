"""Replay hosted subsets of the channel graph, keeping targets unchanged.

The finite route defines the auxiliary tauPrefix by the RHS of tauPrefix_eq.
It does not verify the Riesz interpretation. Linked NinthPass and square
block declarations remain outside this replay.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sys
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'source'
TERT = HERE / 'tertiary'
VERIFY = HERE.parent
PAIRS = VERIFY / 'formal-target-integration/local/prime-pairs'
sys.path.insert(0, str(PAIRS))
import replay_pairs as pairs

green = pairs.green
require = green.require
sha = green.sha256
PIN = 'ba2a065656ec7c638baa601994de3e0245ff6665'
# Exact upstream blob digests and build order from stable-gaussian-pair-upstream.
GAUSSIAN = {
    'Formalism.GammaFactorNonvanishing.RhOfRight': '7e2c0b519ee420192cad8fb281c2d2bfebae2ba553342fd579c81c2aa0bd3dc5',
    'Formalism.Statement': 'ae9733a3faa3c29aaff14c34b886081a05ca9849a50ebabcbd3a2c9df5101482',
    'Formalism.StatementOC': '0249562a8b70df61856f6fdce16afdf17fbe88c9945af4231700503d11027f8a',
    'Formalism.ZeroFreeRegion.Statement': '493eb881ee2f3ca5d041c2326fcdac11634d91e28c64dabc492e731c4745d785',
    'Formalism.ZeroFreeRegion.SmallHeightLogDeriv': 'e7365d4e4f5d41c2112998a82038afb454e31454ffb65b75721a424488999cc1',
    'Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.NormCpowSubLePoint': '6db6866c4f9995a0670e02331299149db2b66484a3f92c422638c8d75608c4ec',
    'Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.DzDifferentiableOn': '4a0699732db0ddcdd91537ee58fae61bdc228052258f50cd35460c435a756827',
    'Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.RiemannZetaOneEqOneSubOfRePos': '8b209c2a6ba51a44e68050de04b9ab23ad667350deaa0a0d8221f4c3ec7abfa4',
    'Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.ZetaGrowth': '8c778748601e610275726fffe9ee67c768e82e4f970961a2ecfd67c906ba00dc',
    'Formalism.LandauZeroFreeBounds.Statement': '5cd1f4d8ad1fac62aca7a5ea5fe5e64b35fe4ffe513b76cd34d340445ff12cb6',
    'Formalism.LandauZeroFreeBounds.NoZeroComplexOf': '9c6b397b521792d5ff504c2ae0c5df4d6a02e2c18b71d6ed0d208e750ab75882',
    'Formalism.StatementU': '8f3f0e446fc494188419e861738af0061a00019b0efbfa8dea63a4c54cd1fd9e',
    'Formalism.ZetaNonvanishingGeneralWeights': '575de9dabb38e714e34ad0b374cbcde69c0f85e887f832c8830b26caa4fc2791',
    'Formalism.ZetaNonvanishingChebyshevWeights': '33f02f0a9087db6afe706c46a634b6b62ace5e38fc9e6d545065395cc93cff96',
    'Formalism.StatementFL': 'a8d866d97246f234ea6f2fc8aa53eb2ed3aef91eb430ca1a43227bb16fb212ea',
    'Formalism.LFunctionBounds.Statement': 'dfa61cf615914092fcbac4e69a1d67a9ca47464c464e1f652fab65c277198f3f',
    'Formalism.LFunctionBounds.PositivityBound': '3dbe3585652c017f2d02800ad8d40bd3564847b6845f659a0eb7dd78266a0085',
    'Formalism.LFunctionBounds.LFunctionBoundsProofs.LFunctionEqGOfOneLt': 'a0de79a9a1b6321a3241295dbd5125083ea6ab0172c8789f798c3413ec2007cb',
    'Formalism.LFunctionBounds.LFunctionBoundsProofs.LPartialSum': 'b4048c955b1c27abda40dada8a5b9f8e1eeb160f58184a3f5895f4d8714d95a5',
    'Formalism.LandauZeroFreeBounds.ExceptionalZeroBounds.LGrowth': 'cd396940bb4deab7e61fb2504a50cb1e95e993b4c045bb929e0506033c22dff7',
    'Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.ZetaInvBound': '952d891c2fdf5ab9212cc8cec5b259ec4042d6a665fc3bca0ec06697e39ff9ee',
    'Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.NormLogDerivLeLamF': 'f923e81d87bc69edf0906d87f671a971bfd8e9bc9051f1fee16212b575a741cf',
    'Formalism.ZeroFreeRegion.ZetaLogDerivativeBounds.LogDerivRight': 'eef7a9d5e7e1ed4bb1f99d100e9161054c9b7fe6c8265b35b61ac0c596077190',
    'Formalism.LandauZeroFreeBounds.ExceptionalZeroBounds.LRight': '45ec16b7324bbd7e8d784faf7e46750bedd52e5646e4367a8d1f320d67aff5cf',
}
LINKED = {'Family384Bridge', 'SmoothToSharp', 'ChannelDyadic'}
LANES = ('independent', 'finite', 'gaussian')


def text(path):
    return path.read_text(encoding='utf8')


def plan():
    targets = {p.stem: p for p in sorted(SOURCE.glob('*.lean'))}
    require(len(targets) == 72, 'Expected 71 modules plus inversion')
    imports = {key: re.findall(r'^import (\S+)', text(p), re.M) for key, p in targets.items()}
    lanes, ordered = {}, []

    def visit(name):
        if name in lanes:
            return lanes[name]
        if name in LINKED or name in ('SignedPrimePairTower', 'SignedPrimePairERH'):
            return 3
        if name == 'TertiaryCounts':
            return 1
        if name in GAUSSIAN:
            return 2
        if name not in targets:
            return 0
        lanes[name] = max(map(visit, imports[name]), default=0)
        ordered.append(name)
        return lanes[name]

    for name in targets:
        visit(name)
    excluded = sorted(set(targets) - {n for n in ordered if lanes[n] < 3})
    require(len(excluded) == 16, f'Unexpected linked set: {excluded}')
    return targets, imports, lanes, ordered, excluded


def generated(folder, name, body):
    dest = folder / (name + '.lean')
    dest.write_text(body, encoding='utf8', newline='\n')
    return dest


def finite_readings(folder):
    """Use exactly the finite RHS of the original tauPrefix theorem.

    No downstream target statement mentions the auxiliary tauPrefix. Keep
    prefix_eq, tauCell, tauCell_eq, tauCell_eq_liu and their proofs intact.
    """
    src = text(PAIRS / 'SignedPrimePairReadings.lean')
    lhs, _ = src[src.index('theorem tauPrefix_eq'):src.index('  rw [tauPrefix,')].split(' := by')
    finite = lhs.split('tauPrefix f n = ')[1]
    body = ('import SignedPrimePairArea\nimport HostedLiuSuffix\n'
            'namespace FieldTarget.PrimePairs\nopen DyadicPrimeWindow Finset LiuStepFive\n'
            'open scoped Classical ArithmeticFunction.vonMangoldt\nnoncomputable section\n'
            + src[src.index('variable (K L'):src.index('def tauPrefix')]
            + 'def tauPrefix (f : ℕ → ℝ) (n : ℕ) : ℝ := ' + finite + '\n'
            + lhs + ' := by rfl\n\n'
            + src[src.index('theorem prefix_eq'):src.index('theorem tauCell_high_suffix')]
            + 'end\nend FieldTarget.PrimePairs\n')
    # The finite moment estimate uses this elementary inequality from the
    # counting module. Retain its exact proof without importing the endgame.
    count = text(PAIRS / 'SignedPrimePairCount.lean')
    start = count.index('theorem cell_kernel_width ')
    stop = count.index('\nvariable (K L', start)
    proof = count[start:stop].rstrip()
    require(proof.count('theorem ') == 1 and ' := by' in proof, 'kernel width extraction')
    body += '\nnamespace FieldTarget.PrimePairs\n' + proof + '\nend FieldTarget.PrimePairs\n'
    query = '#print axioms FieldTarget.PrimePairs.cell_kernel_width'
    require(query in count.splitlines(), query)
    body += query + '\n'
    for name in ('tauPrefix_eq', 'prefix_eq', 'tauCell_eq', 'tauCell_eq_liu'):
        query = '#print axioms FieldTarget.PrimePairs.' + name
        require(query in src.splitlines(), query)
        body += query + '\n'
    return generated(folder, 'HostedFiniteReadings', body)


def tertiary(folder, evidence):
    cuts = {'TertiaryWindow': 'supplied_erh_of_small_moments',
            'TertiaryBridge': 'supplied_erh_of_lift',
            'TertiaryScale': 'supplied_erh_of_suffix_budget'}
    for name, omitted in cuts.items():
        source = text(TERT / (name + '.lean'))
        start = source.index('theorem ' + omitted)
        body = source[:start] + source[source.index('\nend\n', start):]
        skipped = [omitted]
        if name == 'TertiaryWindow':
            body = body.replace('import SignedPrimePairBlockERH', 'import HostedFiniteReadings')
        if name == 'TertiaryBridge':
            body = body[:body.index('theorem large_forces_liu')] + body[body.index('def LiftBudget'):]
            skipped.append('large_forces_liu')
        for item in skipped:
            query = f'#print axioms FieldTarget.PrimePairs.{name}.{item}\n'
            require(body.count(query) == 1, query)
            body = body.replace(query, '')
        retained = []
        for match in re.finditer(r'^theorem (\S+).*?(?=\n(?:theorem |def |end\n|variable )|\Z)', body, re.M | re.S):
            theorem = match[0].rstrip()
            require(theorem in source, f'Altered supplier theorem: {match[1]}')
            retained.append(match[1])
        expected = re.findall(r'^theorem (\S+)', source, re.M)
        require(retained == [n for n in expected if n not in skipped], name)
        evidence[name] = dict(omitted=skipped, retained=retained,
                              originalSha256=sha(TERT / (name + '.lean')))
        yield generated(folder, name, body)


def support(out, lane, evidence):
    """Reuse the pinned hosted pair extraction and add the paint sequence."""
    src = {p.stem: p for p in green.REPLAY_SOURCES}
    if lane == 'independent':
        return [src[n] for n in ('MinimalCompositumFields', 'MinimalCompositumSplitting',
                                 'CylinderPlanimeter', 'CylinderWheelCountArea',
                                 'CylinderCornerInteraction', 'CylinderWeilTrace')]
    folder = out / 'derived'
    shared = pairs.shared_source(folder)
    files = [PAIRS / f'SignedPrimePair{n}.lean' for n in ('Cells', 'Area', 'Distance')]
    files.extend([pairs.suffix_source(folder), finite_readings(folder)])
    files.extend(src[n] for n in (
        'MinimalCompositumFields', 'MinimalCompositumSplitting', 'MinimalCompositumScore',
        'Step5CharacterFilter', 'MinimalCompositumCharacters', 'MinimalCompositumFiniteCells'))
    files.extend([shared, src['CylinderPlanimeter'], src['CylinderWheelCountArea'],
                  src['CylinderCornerInteraction'], src['CylinderWeilTrace'],
                  src['CylinderCubeProbe'], src['CylinderTripletFrames']])
    twist = text(PAIRS / 'SignedPrimePairTwistPaint.lean')
    require(twist.count('import SignedPrimePairTower\n') == 1, 'TwistPaint import')
    files.append(generated(folder, 'SignedPrimePairTwistPaint',
                           twist.replace('import SignedPrimePairTower\n', 'import HostedSharedPairs\n')))
    files.extend(PAIRS / (n + '.lean') for n in (
        'SignedPrimePairFourth', 'SignedPrimePairLiftPaint', 'SignedPrimePairMoon',
        'CylinderTriplePaint', 'CylinderIntegerPlanes', 'CylinderComplexReadout', 'CylinderOrderedPaint'))
    derived = {f.stem: f for f in tertiary(folder, evidence)}
    for n in ('CylinderTertiary', 'TertiaryWindow', 'TertiaryBridge', 'TertiaryLiu',
              'TertiaryScale', 'TertiaryCounts'):
        files.append(derived.get(n, TERT / (n + '.lean')))
    return files


def audit(name, src, output):
    queries = re.findall(r'^[ \t]*#print axioms (\S+)', text(src), re.M)
    reports = re.findall(r"^'(.+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",
                         output, re.M)
    require(queries and len(queries) == len(reports), f'{name}: incomplete axiom log')
    for query, (actual, axioms) in zip(queries, reports):
        require(re.fullmatch(rf'(?:_private\.{name}\.\d+\.)?{re.escape(query)}', actual),
                f'{name}: {actual} vs {query}')
        used = {a.strip() for a in axioms.split(',') if a.strip()}
        require(used <= {'propext', 'Classical.choice', 'Quot.sound'}, f'{name}: {actual}: {used}')
    return len(queries)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ('packet', 'packages', 'out', 'lean'):
        parser.add_argument('--' + flag, type=Path, required=True)
    parser.add_argument('--lane', choices=LANES, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir()
    logs, objects = out / 'logs', out / 'objects'
    logs.mkdir()
    objects.mkdir()
    targets, imports, lanes, order, excluded = plan()
    chosen = [n for n in order if lanes[n] == LANES.index(args.lane)]
    needed = set(chosen)
    for n in reversed(order):
        if n in needed:
            needed.update(set(imports[n]) & targets.keys())
    packet, manifest, verified = green.verify_packet(args.packet.resolve(strict=True))
    packages = green.package_roots(args.packages.resolve(strict=True), manifest['externalPackagePins'])
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [objects, packet / 'objects', *packages])))
    for key in ('LEAN_SRC_PATH', 'LEAN_SYSROOT', 'ERH_BATCH_MODULE', 'ERH_BATCH_OLEAN', 'GH_TOKEN'):
        env.pop(key, None)
    lean = str(args.lean.resolve(strict=True))
    version = green.run([lean, '--version'], env, logs / 'compiler.log')
    require(version == manifest['compiler'], version)
    receipt = dict(lane=args.lane, targets=chosen, excludedLinked=excluded,
                   compiler=version, packetManifestSha256=green.PACKET_MANIFEST,
                   verifiedMembers=verified, modules={}, tertiarySubsets={},
                   finitePrefixInsteadOfRiesz=args.lane != 'independent',
                   upstreamCommit=PIN if args.lane == 'gaussian' else None)
    files = support(out, args.lane, receipt['tertiarySubsets'])

    def save():
        (logs / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n', encoding='utf8')

    def build(name, src, upstream=False):
        path = Path(*name.split('.')).with_suffix('.olean')
        obj = objects / path
        obj.parent.mkdir(parents=True, exist_ok=True)
        require(not obj.exists() and not (packet / 'objects' / path).exists(), f'Shadowed {name}')
        digest = sha(src)
        root = out / 'upstream' if upstream else src.parent
        # This supplier enumerates the full 829 and 853 examples via decide +kernel.
        # On the hosted image its live allocations can exceed the 10 GB process cap.
        memory = [] if name == 'CylinderWeilTrace' else ['-M10000']
        flags = ['-j1', *memory, '--tstack=65536', '-DwarningAsError=true']
        if upstream:
            flags = ['-j1', '-M4500', '--tstack=400000', '-DautoImplicit=false',
                     '-DrelaxedAutoImplicit=false', '-DmaxSynthPendingDepth=3',
                     '-Dpp.unicode.fun=true', '-DmaxHeartbeats=4000000']
        elif src.parent in (SOURCE, TERT, PAIRS, out / 'derived'):
            flags.extend(['-DautoImplicit=false', '-DmaxHeartbeats=4000000'])
        build_log = logs / (name + '.build.log')
        replay_log = logs / (name + '.replay.log')
        print('Building', name, flush=True)
        result = green.run([lean, *flags, f'--root={root}', '-o', str(obj), str(src)], env, build_log)
        require('sorryAx' not in result and "uses 'sorry'" not in result, name)
        audited = None if upstream else audit(name, src, result)
        replay_env = dict(env, ERH_BATCH_MODULE=name, ERH_BATCH_OLEAN=str(obj))
        replay = green.run([lean, '-j1', *memory, '--tstack=65536',
                            '-DwarningAsError=true', str(green.REPLAY)], replay_env, replay_log)
        require(replay == 'KERNEL_REPLAY ' + name and digest == sha(src), name)
        receipt['modules'][name] = dict(sourceSha256=digest, objectSha256=sha(obj),
                                         buildSha256=sha(build_log), replaySha256=sha(replay_log),
                                         axiomReports=audited, unchangedTarget=src.parent == SOURCE)
        save()
        print(replay, flush=True)

    save()
    if args.lane == 'gaussian':
        for name, expected in GAUSSIAN.items():
            rel = name.replace('.', '/') + '.lean'
            url = f'https://raw.githubusercontent.com/Deicyde/riemann-hypothesis/{PIN}/src/{rel}'
            with urlopen(url, timeout=90) as response:
                data = response.read()
            require(hashlib.sha256(data).hexdigest() == expected, f'Upstream mismatch: {name}')
            src = out / 'upstream' / rel
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_bytes(data)
            build(name, src, upstream=True)
        # Finish the four pure analytic targets before loading finite suppliers.
        early = set()
        for name in order:
            if name in needed and all(dep in early or dep in GAUSSIAN or dep.startswith('Mathlib')
                                      or dep in ('Statements', 'RationalPrimePowers') for dep in imports[name]):
                build(name, targets[name])
                early.add(name)
        needed -= early
    for src in files:
        build(src.stem, src)
    for name in order:
        if name in needed:
            build(name, targets[name])
    require(set(chosen) <= receipt['modules'].keys(), 'Incomplete replay')
    receipt['status'] = 'PASS'
    save()
    print(f'{args.lane}: {len(chosen)} assigned targets replayed', flush=True)


if __name__ == '__main__':
    main()
