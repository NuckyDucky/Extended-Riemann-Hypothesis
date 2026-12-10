import PrimeHornFrobenius
import Mathlib.Tactic

/-! Certified chronological slot checkpoints. Each block uses the original
cubicMove, original prime enumeration and original fold, not fitted labels.
The smaller certificates prevent the kernel from reducing the entire
history to 839 in one decide proof. -/
namespace PrimeHorn.InnerPaint

private theorem extend_slots {a b : ℕ} {ps : List ℕ}
    (h : primesBelow b = primesBelow a ++ ps) :
    slotsBefore b = ps.foldl (fun slots p => slots.map (cubicMove p).mapSlot)
      (slotsBefore a) := by
  unfold slotsBefore
  rw [h,List.foldl_append]

private theorem slots_167 : slotsBefore 167 = [1,0,2] :=
  anchor_slots.2.2

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_182 : slotsBefore 182 = [1,2,0] := by
  have hp : primesBelow 182 = primesBelow 167 ++ [167,173,179,181] := by
    decide +kernel
  rw [extend_slots hp,slots_167]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_200 : slotsBefore 200 = [2,0,1] := by
  have hp : primesBelow 200 = primesBelow 182 ++ [191,193,197,199] := by
    decide +kernel
  rw [extend_slots hp,slots_182]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_230 : slotsBefore 230 = [2,0,1] := by
  have hp : primesBelow 230 = primesBelow 200 ++ [211,223,227,229] := by
    decide +kernel
  rw [extend_slots hp,slots_200]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_252 : slotsBefore 252 = [2,0,1] := by
  have hp : primesBelow 252 = primesBelow 230 ++ [233,239,241,251] := by
    decide +kernel
  rw [extend_slots hp,slots_230]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_272 : slotsBefore 272 = [0,2,1] := by
  have hp : primesBelow 272 = primesBelow 252 ++ [257,263,269,271] := by
    decide +kernel
  rw [extend_slots hp,slots_252]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_294 : slotsBefore 294 = [1,2,0] := by
  have hp : primesBelow 294 = primesBelow 272 ++ [277,281,283,293] := by
    decide +kernel
  rw [extend_slots hp,slots_272]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_318 : slotsBefore 318 = [0,2,1] := by
  have hp : primesBelow 318 = primesBelow 294 ++ [307,311,313,317] := by
    decide +kernel
  rw [extend_slots hp,slots_294]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_350 : slotsBefore 350 = [1,2,0] := by
  have hp : primesBelow 350 = primesBelow 318 ++ [331,337,347,349] := by
    decide +kernel
  rw [extend_slots hp,slots_318]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_374 : slotsBefore 374 = [0,2,1] := by
  have hp : primesBelow 374 = primesBelow 350 ++ [353,359,367,373] := by
    decide +kernel
  rw [extend_slots hp,slots_350]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_398 : slotsBefore 398 = [1,2,0] := by
  have hp : primesBelow 398 = primesBelow 374 ++ [379,383,389,397] := by
    decide +kernel
  rw [extend_slots hp,slots_374]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_422 : slotsBefore 422 = [1,0,2] := by
  have hp : primesBelow 422 = primesBelow 398 ++ [401,409,419,421] := by
    decide +kernel
  rw [extend_slots hp,slots_398]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_444 : slotsBefore 444 = [2,1,0] := by
  have hp : primesBelow 444 = primesBelow 422 ++ [431,433,439,443] := by
    decide +kernel
  rw [extend_slots hp,slots_422]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_464 : slotsBefore 464 = [2,0,1] := by
  have hp : primesBelow 464 = primesBelow 444 ++ [449,457,461,463] := by
    decide +kernel
  rw [extend_slots hp,slots_444]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_492 : slotsBefore 492 = [1,2,0] := by
  have hp : primesBelow 492 = primesBelow 464 ++ [467,479,487,491] := by
    decide +kernel
  rw [extend_slots hp,slots_464]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_522 : slotsBefore 522 = [0,1,2] := by
  have hp : primesBelow 522 = primesBelow 492 ++ [499,503,509,521] := by
    decide +kernel
  rw [extend_slots hp,slots_492]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_558 : slotsBefore 558 = [0,1,2] := by
  have hp : primesBelow 558 = primesBelow 522 ++ [523,541,547,557] := by
    decide +kernel
  rw [extend_slots hp,slots_522]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_578 : slotsBefore 578 = [1,0,2] := by
  have hp : primesBelow 578 = primesBelow 558 ++ [563,569,571,577] := by
    decide +kernel
  rw [extend_slots hp,slots_558]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_602 : slotsBefore 602 = [1,0,2] := by
  have hp : primesBelow 602 = primesBelow 578 ++ [587,593,599,601] := by
    decide +kernel
  rw [extend_slots hp,slots_578]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_620 : slotsBefore 620 = [2,0,1] := by
  have hp : primesBelow 620 = primesBelow 602 ++ [607,613,617,619] := by
    decide +kernel
  rw [extend_slots hp,slots_602]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_648 : slotsBefore 648 = [2,1,0] := by
  have hp : primesBelow 648 = primesBelow 620 ++ [631,641,643,647] := by
    decide +kernel
  rw [extend_slots hp,slots_620]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_674 : slotsBefore 674 = [0,2,1] := by
  have hp : primesBelow 674 = primesBelow 648 ++ [653,659,661,673] := by
    decide +kernel
  rw [extend_slots hp,slots_648]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_702 : slotsBefore 702 = [1,0,2] := by
  have hp : primesBelow 702 = primesBelow 674 ++ [677,683,691,701] := by
    decide +kernel
  rw [extend_slots hp,slots_674]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_734 : slotsBefore 734 = [2,0,1] := by
  have hp : primesBelow 734 = primesBelow 702 ++ [709,719,727,733] := by
    decide +kernel
  rw [extend_slots hp,slots_702]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_758 : slotsBefore 758 = [2,1,0] := by
  have hp : primesBelow 758 = primesBelow 734 ++ [739,743,751,757] := by
    decide +kernel
  rw [extend_slots hp,slots_734]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_788 : slotsBefore 788 = [0,1,2] := by
  have hp : primesBelow 788 = primesBelow 758 ++ [761,769,773,787] := by
    decide +kernel
  rw [extend_slots hp,slots_758]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_822 : slotsBefore 822 = [2,1,0] := by
  have hp : primesBelow 822 = primesBelow 788 ++ [797,809,811,821] := by
    decide +kernel
  rw [extend_slots hp,slots_788]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_827 : slotsBefore 827 = [1,0,2] := by
  have hp : primesBelow 827 = primesBelow 822 ++ [823] := by
    decide +kernel
  rw [extend_slots hp,slots_822]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 90000000 in
private theorem slots_839 : slotsBefore 839 = [2,0,1] := by
  have hp : primesBelow 839 = primesBelow 827 ++ [827,829] := by
    decide +kernel
  rw [extend_slots hp,slots_827]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem certified_swap_slots :
    slotsBefore 827 = [1,0,2] ∧ slotsBefore 839 = [2,0,1] ∧
      cubicMove 827 = .swap ∧ cubicMove 839 = .swap :=
  ⟨slots_827,slots_839,by decide +kernel,by decide +kernel⟩

end PrimeHorn.InnerPaint

#print axioms PrimeHorn.InnerPaint.certified_swap_slots
