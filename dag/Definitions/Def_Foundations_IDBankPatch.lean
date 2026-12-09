import Definitions.Def_Foundations_IDSlotWrite
import Definitions.Def_Foundations_IDSlotTransition
/-! # Compiling variable-width verifier bank updates as packet circuits -/
namespace Foundations.IDBankPatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM
open GGMHM GlueP ElGamalM IDHostCircuit MerkleBounds
open IDSlotWrite (code stage)
variable {I : Type} {z : I → ℕ} {a : Input I z}
noncomputable def patch (r : I → ℕ) (hr : Poly z r) (idx bank val : Wire a) : Wire a :=
  let u := tupleW [idx,bank,val]
  let n := fun i => (u.gate i).bound
  u.feed (fun i => stage (n i) (r i)) (fun i s => run (code (n i) (r i)) (ld [1,2,3] [idx.value i s,bank.value i s,val.value i s]) 41)
    (by
      intro i s
      have eq : u.value i s=encodeTuple [idx.value i s,bank.value i s,val.value i s] := by rw [tuple_value];rfl
      have h := u.fits i s;rw [eq] at h ⊢
      rw [stage,run_parseM _ (by unfold Reserved;decide) _ (IDSlotWrite.shape ..).1 (IDSlotWrite.shape ..).2 _ _ _ rfl
        (by intro w hw;have H := (Cascade.PacketRoute.field_len _ _ hw).trans h;dsimp [n];omega)
        (by change _≤6*(u.gate i).bound+3;omega)]) (by
      have hn : Poly z n := u.cost
      have hp := ((hr.add (const 1)).mul (((const 40).mul (hn.add (const 1))).add (const 40))).of_le
        (fun i => IDSlotWrite.count (n i) (r i))
      simp only [stage,List.length_cons,List.length_nil]
      repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow)
theorem value (r : I → ℕ) (hr : Poly z r) (idx bank val : Wire a) (i : I) (s : a.D i)
    (j : Fin (r i)) (l : List W) (valid : j.val<l.length) (ind : idx.value i s=unary j)
    (enc : bank.value i s=encodeTuple l) :
    (patch r hr idx bank val).value i s=encodeTuple (l.set j (val.value i s)) := by
  let u := tupleW [idx,bank,val]
  let n := (u.gate i).bound
  have eq : u.value i s=encodeTuple [idx.value i s,bank.value i s,val.value i s] := by rw [tuple_value];rfl
  have cap := u.fits i s;rw [eq,ind,enc] at cap
  have field (w : W) (hw : w∈[unary j,encodeTuple l,val.value i s]) : w.length≤n := (Cascade.PacketRoute.field_len _ _ hw).trans cap
  change run (code n (r i)) (ld [1,2,3] [idx.value i s,bank.value i s,val.value i s]) 41=_
  rw [ind,enc,IDSlotWrite.eval n _ j _ l j.isLt.le valid]
  all_goals simp [ld,updApp,field _ (by simp : encodeTuple l∈[unary j,encodeTuple l,val.value i s]),field _ (by simp : val.value i s∈[unary j,encodeTuple l,val.value i s])]
end Foundations.IDBankPatch
