import Definitions.Def_Foundations_HomScalarStat

open SigabaNeo Cslib Foundations Foundations.SigmaProtocol Foundations.HomSigmaTape Foundations.HomScalarOps Foundations.HomScalarProtocol
variable {G H : Type} [CommGroup G] [CommGroup H] {D : Encoding G H} {f : G →* H} {μ : PMF G}

/-- Statistical homomorphism protocol security with computed extraction coefficients. -/
theorem Foundations.HomScalarProtocol.computed_sigma [Fintype G] [Fintype H] (O : HomScalarExtraction.Ops)
    (L : Operations D f (HomScalarExtraction.kit O (Nat.card H)) μ) (p : Params)
    (h : p.chalLen=O.challenge) (least : 2^O.challenge≤(Nat.card G*Nat.card H).minFac)
    (dom : NumberKit.Dominated μ (Probability.PMF.uniformOfFintype G) 1 ((1/2:ℝ)^(p.secBits+1))) :
    let I := J D f (HomScalarExtraction.kit O (Nat.card H)) p
    Correct (relation D f) p I ∧ SpecialSound (relation D f) p I ∧ SpecialSHVZK (relation D f) p I := by
  sorry
