import Definitions.Def_Foundations_IntersectionOracle

open SigabaNeo Cslib Foundations Foundations.IntersectionSessions Foundations.IntersectionOracle

theorem solution {u v : ℕ} (p : PRF.Params) (I : Impl PRF.sig) (hprf : PRF.Secure p I)
    (ids : Index u v → BitString p.inLen) (hi : Function.Injective ids) (overlap : Finset (Fin u))
    (F : List Bool → PRF.Funs p.inLen p.outLen)
    (eval : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x, PRF.eval p I k (PRF.funWord x) =
      PMF.pure (PRF.funWord (F k x))) (session : List Bool → BitString p.inLen → Trace → PMF Trace)
    (sim : BitString p.inLen → BitString p.outLen → Trace → PMF Trace) (ε : ℝ) (hε : 0 ≤ ε)
    (hs : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x t,
      Cslib.Probability.CloseTo (session k x t) (sim x (F k x) t) (ENNReal.ofReal ε))
    (encode : View u p.outLen × Trace → List Bool) (P A : Machine) (hp : Realizes p ids overlap sim encode P) :
    let accept := fun law => prob (decision encode A law) (· = [true])
    |accept (real p ids overlap F session) - accept (simulator v p.outLen overlap (ids ∘ Sum.inl) sim)| ≤
      u*ε + Real.sqrt ((overhead p ids hi P : ℝ)*A.cost / 2^p.secBits) := by
  exact privacy p I hprf ids hi overlap F eval session sim ε hε hs encode P A hp
