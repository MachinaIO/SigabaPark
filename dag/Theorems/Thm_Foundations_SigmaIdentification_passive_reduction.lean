import Definitions.Def_Foundations_SigmaIdentification

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SigmaProtocol Foundations.SigmaCompose Foundations.SigmaIdentification
variable {C X Y T Z : Type} [Fintype C] [Nonempty C] (P : Protocol C X Y T Z) (keys : PMF (X × Y))

/-- Theorem 19.15. Independently simulated honest views preserve the complete eavesdropping game law for valid keys. -/
theorem Foundations.SigmaIdentification.passive_reduction (h : P.HVZK) (valid : ∀ k∈keys.support,P.rel k.1 k.2)
    (Q : ℕ) (A : Impersonator (Y × (Fin Q → T × C × Z)) T C Z) :
    (asSigma P).eavesdropAttack keys Q A = (asSigma P).directAttack keys (A.withSimulatedViews P.sim) := by
  sorry
