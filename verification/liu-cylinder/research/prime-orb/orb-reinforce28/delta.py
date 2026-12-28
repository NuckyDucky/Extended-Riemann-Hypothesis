from ledger import *
s=text(BASE/'ReplaySupported.lean')
s=s[:s.index('  IO.FS.writeFile "supported/modules.tsv"')]+'''  let pre : Array Import := #[{module := `RateIndex}]
  let (_, state) ← importModulesCore pre |>.run
  let env ← finalizeImport state pre {} 0 false false (isModule := true)
  let mut delta : Std.HashMap Name ConstantInfo := {}
  for (n,c) in fresh do
    if let some e := env.toKernelEnv.find? n then
      unless e.type == c.type do throw <| IO.userError s!"base changed {n}"
    else delta := delta.insert n c
  IO.println s!"DELTA_FROM_RATE {delta.size} input declarations"
  let rebuilt ← env.toKernelEnv.replay delta
  let mut safe := 0
  for (n,c) in delta do
    if !c.isUnsafe && !c.isPartial then
      safe := safe+1
      let some out := rebuilt.find? n | throw <| IO.userError s!"missing {n}"
      unless out.type == c.type do throw <| IO.userError s!"type changed {n}"
  IO.println s!"DELTA_CHECKED {safe} safe declarations over RateIndex"
''' + s[s.index('  for n in #[`OrbArithmetic.ByOrbit.statement'):]
s=s[:s.index('def writeGraph')]+s[s.index('#eval (show'):]
s=s.replace('  IO.FS.createDirAll "supported"','')
emit(BASE/'ReplayDelta.lean',s)
