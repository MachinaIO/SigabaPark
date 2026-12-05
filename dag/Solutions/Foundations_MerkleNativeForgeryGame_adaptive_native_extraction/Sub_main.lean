import Definitions.Def_Foundations_MerkleNativeForgeryGame

open Foundations Foundations.MerkleNativeForgeryGame SigabaNeo Cslib.Probability.PMF Foundations.MerkleSlotExperiment Foundations.MerkleSlotExtraction
open Foundations.MerkleIssuedTape (W)

theorem solution {S Coins : Type} [Fintype Coins] [Nonempty Coins] (gen : Coins → W × S) (fallback : W × S)
    (b : Budget) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)] (sign : S → W → W → W)
    (verify : Verify) (A : Attacker W W W W)
    (fit : ∀ v∈(honestViews gen fallback (Q*d) id sign A).support,good id verify d Q v → Fits b v) :
    ((honestViews gen fallback (Q*d) id sign A).map (test (good id verify d Q))) true ≤
      (Q*d : ℕ)*(((uniformOfFintype (Fin (Q*d))).bind fun g =>
        (planted gen fallback g id sign A).bind fun v => trial b d verify v g.val) true) := by
  exact Foundations.MerkleNativeForgeryGame.adaptive gen fallback b d Q hd sign verify A fit
