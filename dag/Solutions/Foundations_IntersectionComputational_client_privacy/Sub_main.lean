import Definitions.Def_Foundations_IntersectionComputational

open SigabaNeo Cslib Foundations Foundations.IntersectionSessions Foundations.SessionSplice Foundations.IntersectionComputational

theorem solution {u v : ℕ} (p : PRF.Params) (I : Impl PRF.sig) (hprf : PRF.Secure p I)
    (ids : Index u v → BitString p.inLen) (hi : Function.Injective ids) (overlap : Finset (Fin u))
    (F : Wd → PRF.Funs p.inLen p.outLen)
    (eval : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x, PRF.eval p I k (PRF.funWord x) =
      PMF.pure (PRF.funWord (F k x)))
    (session : Wd → BitString p.inLen → PMF Wd) (sim : BitString p.inLen → BitString p.outLen → PMF Wd)
    (d N H : ℕ) (hm : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x, fits N (session k x))
    (hn : ∀ x y, fits N (sim x y))
    (hs : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x, localBits d (session k x) (sim x (F k x)))
    (header : View u p.outLen → Wd) (hh : ∀ z : Index u v → BitString p.outLen, (header (IntersectionTagView.view overlap z)).length ≤ H)
    (P A : Machine) (hp : IntersectionOracle.Realizes p ids overlap
      (fun x y => extendTrace (sim x y)) (render header) P) :
    |accept (protocol p ids overlap F session header A) -
      accept (decision (render header) A (simulator v p.outLen overlap (ids ∘ Sum.inl)
        (fun x y => extendTrace (sim x y))))| ≤
        u*delta d N (H+u*(2*N+1)) A +
        Real.sqrt ((IntersectionOracle.overhead p ids hi P : ℝ)*A.cost / 2^p.secBits) := by
  exact honest_client p I hprf ids hi overlap F eval session sim d N H hm hn hs header hh P A hp
