import Definitions.Def_Foundations_BLSExchangeRawLaw
import Definitions.Def_Foundations_GQCost

/-! # Cost of the complete raw exchange extractor
The input size includes the concrete native addition and scalar stages.
Masks have one scalar's bit width each, regardless of their values. -/
set_option maxHeartbeats 1500000
namespace Foundations.BLSExchangeRawCost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Pairing BLSExchangeRawStages BLSAggregateWire
open ShamirRoot RSAHashWires RSAHashStages MerkleBounds
structure Args where
  p : Certified.Params
  d : ZMod p.val.q
  u : ZMod p.val.q
  ext : Machine
noncomputable def size (i : Args) := i.p.val.curve.width+i.p.val.q.log2+
  (CurveScalar.machine i.p.val.curve i.p.val.q.log2).bound+(ThresholdBLSTwistAdd.machine i.p).bound+i.ext.cost
abbrev PolySize := Poly size
noncomputable def solver (P : Certified.Params) (d u : ZMod P.val.q) (ext : Machine) :=
  (stages P d u).M.andThenLin ext
theorem uniform : ∃ C e : ℕ, ∀ (P : Certified.Params) d u (ext : Machine),
    (solver P d u ext).cost ≤ C*(size ⟨P,d,u,ext⟩+1)^e := by
  have w : PolySize (fun i => i.p.val.curve.width) := linear (by intro i;unfold size;omega)
  have q : PolySize (fun i => i.p.val.q.log2) := linear (by intro i;unfold size;omega)
  have sc : PolySize (fun i => (CurveScalar.machine i.p.val.curve i.p.val.q.log2).bound) :=
    linear (by intro i;unfold size;omega)
  have tw : PolySize (fun i => (ThresholdBLSTwistAdd.machine i.p).bound) :=
    linear (by intro i;unfold size;omega)
  have ext : PolySize (fun i => i.ext.cost) := linear (by intro i;unfold size;omega)
  have nlen : PolySize (fun i => n i.p) := ((MerkleBounds.const 2).mul w).add (MerkleBounds.const 1)
  have klen : PolySize (fun i => k i.p) := ((MerkleBounds.const 4).mul w).add (MerkleBounds.const 1)
  obtain ⟨K,hK⟩ := BLSChallengeInstall.cost
  have ini : PolySize (fun i => (init i.p).bound) :=
    ((MerkleBounds.const K).mul ((((nlen.add klen).add (MerkleBounds.const 0)).add (MerkleBounds.const 1)).pow 2)).of_le
      fun i => hK _ _ _
  have g1 (i : Args) (x : ZMod i.p.val.q) : (group i.p x).length=n i.p := CurvePoint.point_len ..
  have g₂ (i : Args) (x : ZMod i.p.val.q) : (g2 i.p x).length=k i.p := BLSReference.g2_len ..
  have total : PolySize (fun i => (stages i.p i.d i.u).bound) := by
    unfold stages firstGroup secondGroup
    with_reducible repeat' first | assumption | apply GQCost.sqStage | apply GQCost.sv | apply GQCost.rt
    all_goals simp only [bytes,initLayout,g1args,finish,tuple,width,g1,g₂,length_toBits,
      List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have allM : PolySize (fun i => (solver i.p i.d i.u i.ext).cost) :=
    (((MerkleBounds.const 500000).mul total).mul ext).of_le fun i =>
      (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (stages i.p i.d i.u).cost))
  obtain ⟨C,e,h⟩ := allM
  exact ⟨C,e,fun P d u A => h ⟨P,d,u,A⟩⟩
end Foundations.BLSExchangeRawCost
