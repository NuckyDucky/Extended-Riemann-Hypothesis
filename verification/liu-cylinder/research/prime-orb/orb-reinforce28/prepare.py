"""Freeze the full checked build first. No source or object is modified in the original project."""
from ledger import *
def prepare():
    check(not (SUP/'sealed.json').exists(),'Baseline is sealed. Use a fresh experiment directory for a changed baseline.')
    data,roots,logs=source_pin()
    save(SUP/'files.json',data)
    table(SUP/'axioms.tsv',logs)
    emit(SUP/'roots.txt','\n'.join(roots)+'\n')
    # Extend the existing project replay. Keep the original copyright, import policy and checks.
    s=text(SRC/'ReplayRate.lean')
    def replace(old,new):
        nonlocal s
        check(s.count(old)==1,old)
        s=s.replace(old,new)
    replace('let mut names := #[`RateIndex]', 'let mut names := #['+', '.join('`'+m for m in roots)+']')
    replace('IO.FS.createDirAll "sharp"','IO.FS.createDirAll "supported"')
    replace('mk ".obj"','mk "../orb-arithmetic27/.obj"')
    s=s.replace('"rate/', '"supported/')
    replace('    let skip := ci.isUnsafe', '''    let mut signature : Array String := #[]
    for dep in ci.type.getUsedConstantsAsSet do
      if let some k := ids[dep]? then signature := signature.push (toString k)
    let types := String.intercalate "," signature.toList
    let skip := ci.isUnsafe''')
    replace(r'\t{edges}"',r'\t{edges}\t{types}"')
    replace('  let mut desc := #[]', '''  let mut desc := #[]
  let mut links := #[]''')
    replace('      if upstream i.module then', r'''      links := links.push s!"{m}\t{i.module}"
      if upstream i.module then''')
    replace('  IO.println s!"LOCAL_SCOPE',r'''  IO.FS.writeFile "supported/imports.tsv" (String.intercalate "\n" links.toList ++ "\n")
  IO.println s!"LOCAL_SCOPE''')
    replace('  let rebuilt ← env.toKernelEnv.replay fresh', r'''  let mut resident := #[]
  for (n,ci) in fresh do
    if let some base := env.toKernelEnv.find? n then
      unless ci.type == base.type do throw <| IO.userError s!"upstream type mismatch: {n}"
      resident := resident.push n.toString
  IO.FS.writeFile "supported/resident.txt" (String.intercalate "\n" resident.toList ++ "\n")
  let rebuilt ← env.toKernelEnv.replay fresh''')
    replace('  env.freeRegions)', '''  for n in #[`OrbArithmetic.ByOrbit.statement, `OrbArithmetic.ByFirst.statement,
      `OrbArithmetic.ByDigits.statement, `OrbArithmetic.Sharp.FromChannel.chebotarev,
      `OrbArithmetic.Cylinders.orbit_paid] do
    let some c := rebuilt.find? n | throw <| IO.userError s!"missing endpoint: {n}"
    unless c.isTheorem do throw <| IO.userError s!"expected theorem: {n}"
    IO.println s!"SUPPORTED {n}"
  env.freeRegions)''')
    emit(BASE/'ReplaySupported.lean',s)
    print('Verified full local inventory:',len(data),'modules,',len(roots),'roots,',len(logs),'axiom reports')
if __name__=='__main__':prepare()
