import TurnMoving
import TurnFront
import TurnLocal
import TurnRaw
import TurnPair
import TurnFlat
import TurnPacking
import TurnPaint
import TurnCells
import TurnBounded
import WindingRead
import WindingPrice
import VolumeKernel

open Lean in
run_elab do
  let env ← getEnv
  for m in env.header.moduleNames do
    if m.toString.startsWith "OAI." && (m.toString.contains "Tensor" ||
        m.toString.contains "Price") then
      throwError "Unwanted import {m}"
  logInfo m!"IMPORTS {env.header.moduleNames.size} modules. No OAI tensor or price modules."
