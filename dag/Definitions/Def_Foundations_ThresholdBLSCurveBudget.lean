import Definitions.Def_Foundations_Impl_GGM_HMain
import Definitions.Def_Foundations_GQExtractCost
import Definitions.Def_Foundations_CurveScalar
import Definitions.Def_Foundations_ThresholdBLSTwistScalar

/-! Uniform cost rules for the branch and repeated-round machines used for G1 and G2 operations. -/
namespace Foundations.ThresholdBLSCurveBudget
open SigabaNeo ShamirRoot MerkleBounds GQCost RSAHashWires RSAHashStages
variable {ι : Type} {z : ι → ℕ}

theorem choice (ks : ι → List ℕ) (p a b : ι → Stage)
    (h : Poly z (fun i => bytes (ks i)))
    (hp : Poly z (fun i => (p i).bound)) (ha : Poly z (fun i => (a i).bound))
    (hb : Poly z (fun i => (b i).bound)) :
    Poly z (fun i => (CurveCase.chooseBranch (ks i) (p i) (a i) (b i)).bound) := by
  have htag : Poly z (fun i => bytes (1::ks i)) :=
    ((MerkleBounds.const 3).add h).of_le (fun i => by simp [bytes];omega)
  have hstrip : Poly z (fun i => (CurveCase.strip (ks i)).bound) := by
    apply rt _ _ htag
    exact htag.of_le (fun i => Nat.sub_le _ _)
  exact sqStage (sv _ _ _ h h hp) (GQExtractCost.branchP htag (sqStage hstrip ha) (sqStage hstrip hb))

theorem repeated (S : ι → Stage) (L K : ι → ℕ) (hS : Poly z (fun i => (S i).bound))
    (hl : Poly z L) (hk : Poly z K) :
    Poly z (fun i => (CurveRepeat.repeatStage (S i) (L i) (K i)).bound) := by
  have packet : Poly z (fun i => bytes [L i]) := by
    simpa [bytes] using ((MerkleBounds.const 2).mul hl).add (MerkleBounds.const 1)
  have keep : Poly z (fun i => (CurveRepeat.keep (L i)).M.cost) :=
    (rt _ (fun _ => .input) packet packet).of_le (fun i => (CurveRepeat.keep (L i)).cost)
  have take : Poly z (fun i => (CurveRepeat.unwrap (L i)).M.cost) :=
    (rt _ (fun _ => .reg 0) packet hl).of_le (fun i => (CurveRepeat.unwrap (L i)).cost)
  have cap := ((MerkleBounds.const 2).mul hl).add (MerkleBounds.const 1)
  have loop := (MerkleBounds.const GGMHM.KL).mul (((((cap.add hk).add keep).add take).add (MerkleBounds.const 1)).pow 8)
  exact (loop.of_le (fun i => GGMHM.loopC_le (CurveRepeat.keep (L i)).M (CurveRepeat.unwrap (L i)).M
    (2*L i+1) (K i))).mul (hS.pow 6)

open CurveRound CurveRepeat CurveAffine CurvePoint
private theorem subWidth {a b : ι → ℕ} (ha : Poly z a) : Poly z (fun i => a i-b i) :=
  ha.of_le (fun _ => Nat.sub_le ..)
private theorem minWidth {a b : ι → ℕ} (ha : Poly z a) : Poly z (fun i => min (a i) (b i)) :=
  ha.of_le (fun _ => Nat.min_le_left ..)

local macro "widths" : tactic => `(tactic|
  (simp [slots,bytes,width,tuple,shifted,ThresholdBLSTwistRound.slots,ThresholdBLSTwistRound.shifted];
   with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply subWidth | apply minWidth))

theorem scalar (P : ι → EC) (T : ι → ℕ)
    (hs : Poly z (fun i => size (P i))) (ht : Poly z T)
    (ha : Poly z (fun i => (addition (P i)).bound)) :
    Poly z (fun i => CurveScalar.bound (P i) (T i)) := by
  have hsum : Poly z (fun i => (sum (P i) (T i)).bound) := by
    apply sqStage _ ha
    apply rt <;> widths
  have hselect : Poly z (fun i => (selected (P i) (T i)).bound) := by
    exact choice _ _ _ _ (by widths) (by apply rt <;> widths) hsum (by apply rt <;> widths)
  have hround : Poly z (fun i => (roundM (P i) (T i)).bound) := by
    apply sqStage (sv _ _ _ _ _ hselect) (sqStage (sv _ _ _ _ _ ha) (rt _ _ _ _))
    all_goals widths
  have hloop := repeated _ (fun i => bytes (slots (P i) (T i))) (fun i => T i+1) hround
    (by widths) (ht.add (MerkleBounds.const 1))
  apply sqStage _ (sqStage hloop _)
  all_goals apply rt <;> widths

theorem twist (P : ι → Pairing.Certified.Params) (T : ι → ℕ)
    (hs : Poly z (fun i => ThresholdBLSTwistPorts.pointSize (P i))) (ht : Poly z T)
    (ha : Poly z (fun i => (ThresholdBLSTwistAdd.machine (P i)).bound)) :
    Poly z (fun i => (ThresholdBLSTwistScalar.machine (P i) (T i)).bound) := by
  have hsum : Poly z (fun i => (ThresholdBLSTwistRound.sum (P i) (T i)).bound) := by
    apply sqStage _ ha
    apply rt <;> widths
  have hselect : Poly z (fun i => (ThresholdBLSTwistRound.selected (P i) (T i)).bound) := by
    exact choice _ _ _ _ (by widths) (by apply rt <;> widths) hsum (by apply rt <;> widths)
  have hround : Poly z (fun i => (ThresholdBLSTwistRound.roundM (P i) (T i)).bound) := by
    apply sqStage (sv _ _ _ _ _ hselect) (sqStage (sv _ _ _ _ _ ha) (rt _ _ _ _))
    all_goals widths
  have hloop := repeated _ (fun i => bytes (ThresholdBLSTwistRound.slots (P i) (T i))) (fun i => T i+1) hround
    (by widths) (ht.add (MerkleBounds.const 1))
  apply sqStage _ (sqStage hloop _)
  all_goals apply rt <;> widths

end Foundations.ThresholdBLSCurveBudget
