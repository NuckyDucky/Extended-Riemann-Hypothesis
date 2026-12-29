import PrimeOrbQuaternion29
import PrimeOrbAreaFull29

/-!
# Installing the ordered quaternion integral in both price routes

Start from AreaFull's checked consumers and replace its two closure proofs.
Only affected declarations are rechecked. The underlying terms adapt OpenAI
math, Tensor/Diagonal (Apache-2.0, 0a7d702ba75db81ba09de7600adeefcd637588c1),
and the local Prime Orb energy argument.
-/
namespace PrimeOrb.QuaternionPrice
open Lean PrimeOrb.AreaFull
open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open private Patch.Network.Joint.area_subst
  from OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchNetwork
set_option maxRecDepth 6500

example : type_of% (@Map.area_cons_closed) := @QuaternionArea.close
example : type_of% (@Patch.Network.Joint.area_subst) := @QuaternionArea.graft

def fresh (x : Name) := `PrimeOrb.QuaternionPrice.Changed ++ privateToUserName x

set_option maxHeartbeats 10000000 in
run_cmd do
  let mut changes : Std.HashMap Name Name := {}
  changes := changes.insert ``SignedArea.close ``QuaternionArea.close
  changes := changes.insert ``SignedArea.graft ``QuaternionArea.graft
  for x in consumers do
    let prev := destination x
    let ci ← getConstInfo prev
    if ci.type.getUsedConstants.any changes.contains then throwError "unexpected type change in {prev}"
    if (ci.value? true).any (fun e => e.getUsedConstants.any changes.contains) then
      let .thmInfo a := ci | throwError "unexpected definition {prev}"
      let name := fresh x
      let value := a.value.replace fun
        | .const c us => (changes.get? c).map (.const · us)
        | _ => none
      if value == a.value then throwError "no change in {prev}"
      Elab.Command.liftCoreM <| addDecl <| .thmDecl { a with name, all := [name], value }
      changes := changes.insert prev name
  unless changes.size == 31 do throwError "unexpected closure count {changes.size}"
  logInfo m!"Two closure suppliers replaced, {changes.size - 2} consumer proofs rechecked"

theorem pair : type_of% (@OrbArithmetic.price_pair) :=
  @PrimeOrb.QuaternionPrice.Changed.PrimeOrb.Direct.pair_by_energy

end PrimeOrb.QuaternionPrice

#print axioms PrimeOrb.QuaternionPrice.Changed.PrimeOrb.Slots.windows
#print axioms PrimeOrb.QuaternionPrice.Changed.PrimeOrb.Descent.failed_patch_by_energy
#print axioms PrimeOrb.QuaternionPrice.pair
