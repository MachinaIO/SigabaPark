import Definitions.Def_Foundations_SigmaOrActive

open Cslib Cslib.Probability Foundations.SigmaOrActive Foundations.SigmaCompose Foundations.SigmaImpersonation
variable {C X Y T Z S : Type} [AddCommGroup C] [Fintype C] [DecidableEq C] (P : Protocol C X Y T Z) (A : Attack C Y T Z S) (keygen : PMF (X × Y)) (probe : Sum X X → Y × Y → PMF S)

/-- Theorem 19.22. For any witness-independent probe the constructed OR identification inverter succeeds on an external one-way challenge with probability at least half the rewinding bound. -/
theorem solution (hs : P.Sound) (valid : ∀ k∈keygen.support,P.rel k.1 k.2)
    (wi : ∀ (l r : X × Y), P.rel l.1 l.2 → P.rel r.1 r.2 →
      probe (.inl l.1) (l.2,r.2)=probe (.inr r.1) (l.2,r.2)) :
    let ε := (Forking.accept (coins keygen probe false) (run (orP P P) A) true).toReal
    (ε^2 - ε/Fintype.card C)/2 ≤ (game P A keygen probe true).toReal := by
  exact inversion P A keygen probe hs valid wi
