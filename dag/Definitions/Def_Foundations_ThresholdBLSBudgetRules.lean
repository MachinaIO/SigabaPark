import Definitions.Def_Foundations_ThresholdBLSScalarBudget
import Definitions.Def_Foundations_ThresholdBLSVectorCost
import Definitions.Def_Foundations_Cascade_PacketChain

/-! Composition rules for parameter-dependent clocks and for the actual batched BLS row processors. -/
set_option maxHeartbeats 1200000
namespace Foundations.ThresholdBLSBudgetRules
open SigabaNeo Pairing MerkleBounds GQCost RSAHashWires RSAHashStages ShamirRoot
variable {ι : Type} {z : ι → ℕ}
theorem along {α : Type} {f g : α → ℕ} (p : ι → α) (h : Poly f g)
    (hf : Poly z (fun i => f (p i))) : Poly z (fun i => g (p i)) := by
  obtain ⟨a,b,h⟩ := h
  exact ((MerkleBounds.const a).mul ((hf.add (MerkleBounds.const 1)).pow b)).of_le (fun i => h (p i))
theorem actual {s : ι → Stage} (h : Poly z (fun i => (s i).bound)) :
    Poly z (fun i => (s i).M.cost) := h.of_le (fun _ => Stage.cost _)
theorem time {m : ι → Machine} (h : Poly z (fun i => (m i).cost)) :
    Poly z (fun i => (m i).time) := h.of_le (fun i => (m i).time_le_cost)
theorem series {a : ι → Stage} {b : ι → ℕ → Stage} (ha : Poly z (fun i => (a i).bound))
    (hb : ∀ (x : ι → ℕ),Poly z x → Poly z (fun i => (b i (x i)).bound)) :
    Poly z (fun i => (Cascade.PacketChain.chain (a i) (b i)).bound) :=
  sqStage ha (hb _ ha)
theorem carry {a : ι → Stage} {m b : ι → ℕ → Stage} (ha : Poly z (fun i => (a i).bound))
    (hm : ∀ (x : ι → ℕ),Poly z x → Poly z (fun i => (m i (x i)).bound))
    (hb : ∀ (x : ι → ℕ),Poly z x → Poly z (fun i => (b i (x i)).bound)) :
    Poly z (fun i => (Cascade.PacketChain.carry (a i) (m i) (b i)).bound) :=
  series ha (fun x hx => series (GQExtractCost.carry hx (hm x hx)) hb)

open ThresholdBLSRowTape
theorem row (k w : ι → ℕ) (zero : ι → List Bool) (s : ι → Stage) (hk : Poly z k) (hw : Poly z w)
    (h0 : Poly z (fun i => (zero i).length)) (hs : Poly z (fun i => (s i).bound)) :
    Poly z (fun i => (ThresholdBLSRowTape.machine (k i) (w i) (zero i) (s i)).bound) := by
  apply sqStage (sv _ _ _ _ _ hs) (sqStage (rt _ _ _ _) hs)
  all_goals simp [slots,ThresholdBLSRowTape.first,second,bytes,width,tuple]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul

variable (P : ι → Certified.Params)
theorem field (h : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) :
    Poly z (fun i => ThresholdBLSExtensionCost.widthP (P i)) :=
  h.of_le (fun i => Nat.le_add_right ..)
theorem kPoly (h : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) : Poly z (fun i => k (P i)) :=
  (h.of_le (f:=fun i => (P i).val.q.log2) (fun i => Nat.le_add_left ..)).add (MerkleBounds.const 1)
theorem g1WidthP (h : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) : Poly z (fun i => g1Width (P i)) :=
  ((MerkleBounds.const 2).mul (along P ThresholdBLSTwistBudget.coordWidth (field P h))).add (MerkleBounds.const 1)
theorem g2WidthP (h : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) :
    Poly z (fun i => ThresholdBLSTwistPorts.pointSize (P i)) := along P ThresholdBLSTwistBudget.pointWidth (field P h)

theorem rows1 (h : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) :
    Poly z (fun i => (g1 (P i)).M.cost) := by
  apply actual (s:=fun i => g1 (P i))
  apply row (fun i => k (P i)) (fun i => g1Width (P i)) (fun i => ThresholdBLSLinear.encode (P i) 0) (fun i => CurveScalar.machine (P i).val.curve (P i).val.q.log2) (kPoly P h) (g1WidthP P h) _ (along (f:=ThresholdBLSScalarBudget.size) (g:=fun p => CurveScalar.bound p.val.curve p.val.q.log2) P ThresholdBLSScalarBudget.base h)
  simpa only [g1_len] using g1WidthP P h
theorem rows2 (h : Poly z (fun i => ThresholdBLSScalarBudget.size (P i))) :
    Poly z (fun i => (g2 (P i)).M.cost) := by
  apply actual (s:=fun i => g2 (P i))
  apply row (fun i => k (P i)) (fun i => ThresholdBLSTwistPorts.pointSize (P i)) (fun i => (P i).val.encTwist none) (fun i => ThresholdBLSTwistScalar.machine (P i) (P i).val.q.log2) (kPoly P h) (g2WidthP P h) _ (along (f:=ThresholdBLSScalarBudget.size) (g:=fun p => (ThresholdBLSTwistScalar.machine p p.val.q.log2).bound) P ThresholdBLSScalarBudget.twist h)
  simpa only [ThresholdBLSTwistPorts.point_len] using g2WidthP P h

theorem batch (n w : ι → ℕ) (m : ι → Machine) (hk : Poly z (fun i => k (P i))) (hn : Poly z n)
    (hw : Poly z w) (hm : Poly z (fun i => (m i).cost)) :
    Poly z (fun i => (ThresholdBLSRowBatch.batch (P i) (n i) (w i) (m i)).cost) :=
  along (fun i => (⟨P i,n i,w i,m i⟩ : ThresholdBLSVectorCost.Inputs)) ThresholdBLSVectorCost.uniform (((hk.add hn).add hw).add hm)

end Foundations.ThresholdBLSBudgetRules
