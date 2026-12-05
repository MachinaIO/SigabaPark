import Definitions.Def_Foundations_ComputationalViews

open Foundations Foundations.ComputationalViews
open Cslib Crypto.Protocols.SigmaProtocol Probability SigmaCompose SigmaIdentification
variable {C X Y T Z S : Type} [Fintype C] [Nonempty C]
variable (P : Protocol C X Y T Z) (keyGen : PMF (X × Y)) (Q : ℕ)

/-- The real eavesdropping success equals the direct impersonator’s success plus Q times the signed advantage of one randomized single-conversation test. -/
theorem Foundations.ComputationalViews.eavesdrop_bound (valid : ∀ k∈keyGen.support,P.rel k.1 k.2)
    (A : Impersonator (Y × RepeatedID.Views C T Z Q) T C Z) :
    let B := challengeGame P keyGen Q (directTest P Q A)
    ((asSigma P).eavesdropAttack keyGen Q A true).toReal =
      ((asSigma P).directAttack keyGen (A.withSimulatedViews P.sim) true).toReal +
      Q*((B false true).toReal-(B true true).toReal) := by
  sorry
