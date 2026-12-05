import Definitions.Def_Foundations_ThresholdVESSBitPlan

open Foundations
open Foundations.ThresholdVESSBitPlan
open ElGamalStatementSigma ElGamalBitCoins
variable {q N k d : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
open Foundations.ThresholdVESSBitPlan

theorem solution (g : G) [DecidableEq G] (pk : Fin N → G) (x : Fin N → ThresholdVESSBitPlan.Z q) (a : Fin k → ThresholdVESSBitPlan.Z q)
    (r : Fin N → Fin d → ThresholdVESSBitPlan.Z q) (hw : q≤2^d) (i : Fin N) :
    let T := plan g pk x a r
    (∀ j,(bitP g (Function.Embedding.refl (ThresholdVESSBitPlan.Z q))).rel
      (witness (bits d (ThresholdFeldmanSharing.share a (x i)).val j) (r i j)) (choices g (bitStatement pk T i j))) ∧
    (cp g (Function.Embedding.refl (ThresholdVESSBitPlan.Z q))).rel (fold d (r i)) (link pk x T i) := by
  apply Foundations.ThresholdVESSBitPlan.planned (g:=g) (pk:=pk) (x:=x) (a:=a) (r:=r) (hw:=hw) (i:=i) <;> assumption
