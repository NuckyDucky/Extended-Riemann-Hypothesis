import LeanChecker

#eval do
  for name in [`DirichletFieldApplications, `CompactDirichletComposition] do
    replayFromImports name
    IO.println s!"KERNEL_REPLAY {name}"
