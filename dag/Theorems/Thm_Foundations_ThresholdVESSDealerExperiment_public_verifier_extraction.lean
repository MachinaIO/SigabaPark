import Definitions.Def_Foundations_ThresholdVESSDealerExperiment

open Foundations Foundations.ThresholdVESSDealerExperiment
open SigabaNeo Cslib ROM ThresholdVESSBitPlan ThresholdVESSDealerSound ThresholdVESSDealerExtract
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)
variable (idx : Fin k → Fin N) (sk : Fin k → ZMod q)

/-- An adaptive malicious dealer wins the actual public verification experiment with an unexplained board with probability at most (Q+1) divided by the challenge space size. -/
theorem Foundations.ThresholdVESSDealerExperiment.public_verifier_extraction (w b n : ℕ) (h : ROM.Params) (hw : P≤2^w) (hg : g≠0) (bits : 2^h.outLen≤q)
    (A : Dealer (N:=N) (k:=k) (d:=d) H) (Q : ℕ) (hq : A.IsQueryBounded Q)
    (nodes : Function.Injective (x ∘ idx)) (keys : ∀ j,pk (idx j)=sk j • g)
    (gen : Function.Bijective (fun a : ZMod q => a • g)) :
    (game H g pk x w b n h A).toOuterMeasure {z | z.2.1=true ∧ ¬explains H g pk x z.1 (extract H g x idx sk z.1)}≤
      (Q+1:ℕ)*(1/2^h.outLen) := by
  sorry
