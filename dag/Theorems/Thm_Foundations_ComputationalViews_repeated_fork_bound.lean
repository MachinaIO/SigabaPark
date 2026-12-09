import Definitions.Def_Foundations_ComputationalViews

open Foundations Foundations.ComputationalViews
open Cslib Crypto.Protocols.SigmaProtocol Probability SigmaCompose SigmaIdentification
variable {C X Y T Z S : Type} [Fintype C] [Nonempty C]
variable (P : Protocol C X Y T Z) (keyGen : PMF (X × Y)) (Q : ℕ)
variable [DecidableEq C] {r : ℕ} (start : Y → RepeatedID.Views C T Z Q → PMF S)
variable (A : SigmaImpersonation.Adversary C Y T Z S r)

/-- The real repeated-impersonation success is at most the public-key extraction bound plus Q times the signed advantage of one randomized single-conversation test. -/
theorem Foundations.ComputationalViews.repeated_fork_bound (hs : P.Sound) (valid : ∀ k∈keyGen.support,P.rel k.1 k.2) :
    let B := challengeGame P keyGen Q (repeatTest P Q start A)
    let realCoins := RepeatedID.initial keyGen Q start (fun k => (asSigma P).conversation k.1 k.2)
    let simCoins := (keyGen.map Prod.snd).bind fun y =>
      (RepeatedID.publicStart P Q start y).map (y,·)
    let extracted := (Forking.fork simCoins (SigmaImpersonation.run P A)).map
      (SigmaImpersonation.recover (r:=r) P)
    (Forking.accept realCoins (SigmaImpersonation.run P A) true).toReal ≤
      r / (Fintype.card C : ℝ) + Real.sqrt (r*(extracted.map (SigmaImpersonation.win P) true).toReal) +
        Q*((B false true).toReal-(B true true).toReal) := by
  sorry
