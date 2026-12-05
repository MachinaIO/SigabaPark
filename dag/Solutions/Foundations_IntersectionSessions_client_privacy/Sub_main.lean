import Definitions.Def_Foundations_IntersectionSessions

open SigabaNeo Foundations Foundations.IntersectionSessions Cslib Cslib.Probability
open scoped ENNReal

theorem solution {u v : ℕ} (p : PRF.Params) (I : Impl PRF.sig)
    (ids : Index u v → BitString p.inLen) (hi : Function.Injective ids) (overlap : Finset (Fin u))
    (F : Word → PRF.Funs p.inLen p.outLen)
    (eval : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x, PRF.eval p I k (PRF.funWord x) =
      PMF.pure (PRF.funWord (F k x))) (session : Word → BitString p.inLen → Trace → PMF Trace)
    (sim : BitString p.inLen → BitString p.outLen → Trace → PMF Trace) (ε : ℝ) (hε : 0 ≤ ε)
    (hs : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x t,
      CloseTo (session k x t) (sim x (F k x) t) (ENNReal.ofReal ε))
    (encode : View u p.outLen × Trace → Word) (A : Machine) :
    let accept := fun law => prob (decision encode A law) (· = [true])
    let test := fun law => accept (oracle p ids overlap (post (ids ∘ Sum.inl) sim) law)
    |accept (real p ids overlap F session) - accept (simulator v p.outLen overlap (ids ∘ Sum.inl) sim)| ≤
      u*ε + |test (PRF.realFun p I) - test (PRF.idealFun p)| := by
  exact client p I ids hi overlap F eval session sim ε hε hs encode A
