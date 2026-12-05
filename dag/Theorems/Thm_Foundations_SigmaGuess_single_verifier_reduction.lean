import Definitions.Def_Foundations_SigmaGuess

open Cslib Foundations.SigmaCompose Foundations.SigmaImpersonation Foundations.SigmaGuess
variable {C X Y T Z S : Type} [Fintype C] [Nonempty C] {r : ℕ} [NeZero r] (P : Protocol C X Y T Z) (A : Adversary C Y T Z S r)

/-- Lemma 19.6. The single-verifier wrapper embeds the external challenge in the guessed position and achieves exactly one r-th of the repeated success probability. -/
theorem Foundations.SigmaGuess.single_verifier_reduction (coins : PMF (Y × S)) :
    single P A coins true = ((nominated P A coins).map Option.isSome true)/r := by
  sorry
