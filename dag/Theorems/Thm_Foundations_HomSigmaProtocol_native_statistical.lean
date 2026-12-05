import Definitions.Def_Foundations_HomSigmaStat

open SigabaNeo Foundations Cslib Foundations.SigmaProtocol Foundations.HomSigmaTape Foundations.HomSigmaProtocol
variable {G H : Type} [CommGroup G] [CommGroup H] {D : Encoding G H} {f : G →* H} {K : Kit} {μ : PMF G}

/-- One extra bit of sampler precision gives special statistical HVZK. -/
theorem Foundations.HomSigmaProtocol.native_statistical [Fintype G] (L : Laws D f K μ) (p : Params) (h : p.chalLen=K.challenge)
    (dom : NumberKit.Dominated μ (Probability.PMF.uniformOfFintype G) 1 ((1/2:ℝ)^(p.secBits+1))) :
    SpecialSHVZK (relation D f) p (J D f K p) := by
  sorry
