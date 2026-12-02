import LeanChecker

#eval do
  for moduleName in [`CenteredFieldScope, `NonCMFieldDescent, `SplitAt59, `AllFieldGreenRanks] do
    replayFromImports moduleName
    IO.println s!"KERNEL_REPLAY {moduleName}"
