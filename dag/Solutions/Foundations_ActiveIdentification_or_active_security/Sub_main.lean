import Definitions.Def_Foundations_ActiveIdentification

open Cslib Cslib.Probability Foundations.SigmaCompose Foundations.SigmaProbe Foundations.ActiveIdentification Foundations.SigmaImpersonation Foundations
variable {C X Y T Z R S : Type} [Fintype C] [DecidableEq C]

/-- Theorem 19.22. For concurrent one-response sessions of the honest OR protocol, the external-key inverter succeeds with probability at least one half times epsilon squared minus epsilon over N, with the factor applied to the entire difference. -/
theorem solution [AddCommGroup C] (P : Protocol C X Y T Z) (A : SigmaOrActive.Attack C Y T Z S)
    (keys : PMF (X × Y)) (hs : P.Sound) (hv : P.HVZK) (valid : ∀ k∈keys.support,P.rel k.1 k.2)
    (n : ℕ) (rng : Y × Y → PMF R) (D : Y × Y → R → List (Session C (T × T) (C × Z × Z)) → PMF S)
    (single : ∀ y s, Legal (D y s)) :
    let probe := output (orP P P) n rng D
    let ε := (Forking.accept ((Probability.PMF.uniformOfFintype Bool).bind (SigmaOrActive.coins keys probe))
      (run (orP P P) A) true).toReal
    (ε^2-ε/Fintype.card C)/2 ≤ (SigmaOrActive.game P A keys probe true).toReal := by
  exact or_inversion P A keys hs hv valid n rng D single
