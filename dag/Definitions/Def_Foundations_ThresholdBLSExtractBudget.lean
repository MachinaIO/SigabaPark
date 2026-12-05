import Definitions.Def_Foundations_ThresholdBLSBudgetRules
import Definitions.Def_Foundations_ThresholdBLSDynamicTail
import Definitions.Def_Foundations_PrimeShamirTapeBudget
import Definitions.Def_Foundations_NextBitInline

/-! Bit-width costs of the selected-key sum and the accountable extraction machine. -/
set_option maxHeartbeats 1200000
namespace Foundations.ThresholdBLSExtractBudget
open SigabaNeo SigabaNeo.Tape Prog SigabaNeo.Lattices.Algo Pairing MerkleBounds GQCost
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSBudgetRules ThresholdBLSRowTape
open ThresholdBLSSelectedSum SubsetSumVerifyTape

theorem sumCost (w n q : ℕ) :
    (ThresholdBLSSelectedSum.machine w n q).cost ≤
      1000000000000000000*(n*w+n+(2*(n*w)+4*w+10+scanCount w n)+10)^3 := by
  have hm := NextBitHandler.moveFlags (6:Fin 20) 0 (n*w)
  have hp : Fits (prepare w n q) (2*(n*w)+4*w+10) := by
    apply loopFits (p:=prepare w n q) ⟨hm.1,loopFree_putW ..,loopFree_putW ..⟩
    simp only [prepare,pcount,hm.2,pcount_putW,length_toBits]
    omega
  exact PrimeShamirTape.compiled (seqFits hp (scanFits w n)) _ _

variable {ι : Type} {z : ι → ℕ}
theorem word (P : ι → Certified.Params) (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) :
    Poly z (fun i => ThresholdBLSExtractTape.w (P i)) := by
  have hk := kPoly P hp
  apply (hk.add (MerkleBounds.const 2)).of_le
  intro i
  have h := Nat.size_le.2 (Nat.lt_log2_self (n := (P i).val.q))
  simp only [ThresholdBLSExtractTape.w,AdditivePad.width,k]
  omega

theorem selected (P : ι → Certified.Params) (n : ι → ℕ)
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) :
    Poly z (fun i => (ThresholdBLSSelectedSum.machine (ThresholdBLSExtractTape.w (P i))
      (n i) (P i).val.q).cost) := by
  have hw := word P hp
  refine Poly.of_le ?_ (fun i => sumCost (ThresholdBLSExtractTape.w (P i)) (n i) (P i).val.q)
  unfold scanCount
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem negative (P : ι → Certified.Params) (n : ι → ℕ)
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) :
    Poly z (fun i => (AdditivePad.machine (P i).val.q true).cost) := by
  have hw := word P hp
  exact actual (s:=fun i => CurveField.pad (P i).val.q true)
      (along (f:=CurveField.W) (g:=fun q => (CurveField.pad q true).bound) (fun i => (P i).val.q)
        (ThresholdBLSFieldCost.op CurveField.Op.minus) hw)

theorem sumStage (P : ι → Certified.Params) (n : ι → ℕ)
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) :
    Poly z (fun i => (ThresholdBLSExtractTape.sumStage (P i) (n i)).bound) := by
  have hw := word P hp
  have hg := g1WidthP P hp
  have hs := selected P n hp hn
  unfold ThresholdBLSExtractTape.sumStage
  apply sv _ _ _ _ _ hs <;> simp [ThresholdBLSExtractTape.widths,bytes,width]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem negativeStage (P : ι → Certified.Params) (n : ι → ℕ)
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) :
    Poly z (fun i => (ThresholdBLSExtractTape.negative (P i) (n i)).bound) := by
  have hw := word P hp
  have hg := g1WidthP P hp
  have hpad := negative P n hp hn
  unfold ThresholdBLSExtractTape.negative
  apply sv _ _ _ _ _ hpad <;> simp [ThresholdBLSExtractTape.widths,bytes,width,AdditivePad.word,length_toBits]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

theorem core (P : ι → Certified.Params) (n : ι → ℕ)
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) :
    Poly z (fun i => (ThresholdBLSExtractTape.machine (P i) (n i)).bound) := by
  have hw := word P hp
  have hg := g1WidthP P hp
  have hk := kPoly P hp
  have hcurve : Poly z (fun i => (CurveScalar.machine (P i).val.curve (P i).val.q.log2).bound) :=
    along (f:=ThresholdBLSScalarBudget.size) (g:=fun p => CurveScalar.bound p.val.curve p.val.q.log2) P ThresholdBLSScalarBudget.base hp
  have r : Poly z (fun i => (route (ThresholdBLSExtractTape.w (P i)::ThresholdBLSExtractTape.w (P i)::ThresholdBLSExtractTape.widths (P i) (n i))
      (tuple [.take (k (P i)) (.reg 0),.reg 4,.reg 5])).bound) := by
    have hm : Poly z (fun i => min (k (P i)) (ThresholdBLSExtractTape.w (P i))) := hk.of_le (fun _ => Nat.min_le_left ..)
    apply rt <;> simp [ThresholdBLSExtractTape.widths,bytes,width,tuple]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  exact sqStage (sumStage P n hp hn) (sqStage (negativeStage P n hp hn) (sqStage r hcurve))
open ThresholdBLSAccountWires ThresholdBLSExtractRoutes
open Yao.PrepWriter Cascade.PacketRoute
local macro "route_cost" : tactic => `(tactic|
  (simp [Cascade.PacketRoute.route,Yao.PrepWriter.tuple,Yao.PrepWriter.cat,Yao.PrepWriter.framed,
    lit,Cascade.PacketRoute.field,slice]
   with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow))

theorem padded (P : ι → Certified.Params) (n b : ι → ℕ)
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) (hb : Poly z b) :
    Poly z (fun i => (ThresholdBLSExtractPad.machine (P i) (n i) (b i)).bound) := by
  have hw := hn.mul (word P hp)
  unfold ThresholdBLSExtractPad.machine
  apply ThresholdBLSBudgetRules.carry
  · unfold ThresholdBLSExtractRoutes.first firstW
    route_cost
  · intro L hL
    exact wire hw hw
  intro L hL
  apply ThresholdBLSBudgetRules.carry
  · unfold ThresholdBLSExtractRoutes.second secondW
    route_cost
  · intro M hM
    exact wire hn hn
  intro M hM
  apply series
  · unfold ready readyW
    route_cost
  · intro X hX
    exact core P n hp hn

theorem tail (P : ι → Certified.Params) (n b : ι → ℕ)
    (hp : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) (hn : Poly z n) (hb : Poly z b) :
    Poly z (fun i => (ThresholdBLSDynamicTail.tail (P i) (n i) (b i)).bound) := by
  unfold ThresholdBLSDynamicTail.tail ThresholdBLSDynamicTail.correct
  apply series
  · unfold openSave openSaveW
    route_cost
  intro L hL
  apply series
  · unfold openFields openFieldsW
    route_cost
  intro M hM
  apply ThresholdBLSBudgetRules.carry
  · unfold args argsW
    route_cost
  · intro X hX
    exact padded P n X hp hn hX
  · intro X hX
    unfold ThresholdBLSAccountWires.pack packW
    route_cost

end Foundations.ThresholdBLSExtractBudget
