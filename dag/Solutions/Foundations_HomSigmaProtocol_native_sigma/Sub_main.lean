import Definitions.Def_Foundations_HomSigmaProtocol

open SigabaNeo Foundations Foundations.SigmaProtocol Foundations.HomSigmaProtocol Foundations.HomSigmaTape Cslib
variable {G H : Type} [CommGroup G] [CommGroup H] {D : Encoding G H} {f : G →* H} {K : Kit} {μ : PMF G}

/-- Completeness, special soundness and special HVZK of the five-entry homomorphism compiler. -/
theorem solution [Fintype G] [Fintype H] (L : Laws D f K μ) (p : Params) (h : p.chalLen=K.challenge) (least : 2^K.challenge≤(Nat.card G*Nat.card H).minFac) (coins : μ=Probability.PMF.uniformOfFintype G) :
    Correct (relation D f) p (J D f K p) ∧ SpecialSound (relation D f) p (J D f K p) ∧ SpecialHVZK (relation D f) p (J D f K p) := by
  exact ⟨correct L p h,sound L p h least,perfect L p h coins⟩
