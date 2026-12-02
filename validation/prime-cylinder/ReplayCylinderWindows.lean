import LeanChecker

#eval do
  replayFromImports `CylinderPartnerMarks
  IO.println "KERNEL_REPLAY CylinderPartnerMarks"
  replayFromImports `CylinderTensorWeight
  IO.println "KERNEL_REPLAY CylinderTensorWeight"
  replayFromImports `CylinderDyadicWindows
  IO.println "KERNEL_REPLAY CylinderDyadicWindows"
