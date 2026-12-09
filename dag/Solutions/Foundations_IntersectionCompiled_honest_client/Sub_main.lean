import Definitions.Def_Foundations_IntersectionCompiled

open SigabaNeo Cslib Foundations Foundations.IntersectionCompiled Foundations.IntersectionSessions Foundations.IntersectionComputational Foundations.SessionSplice Foundations.IntersectionSimulator

theorem solution {u v : ℕ} (p : PRF.Params) (I : Impl PRF.sig) (hprf : PRF.Secure p I)
    (ids : Index u v → BitString p.inLen) (hi : Function.Injective ids) (overlap : Finset (Fin u))
    (F : Wd → PRF.Funs p.inLen p.outLen) (eval : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x,
      PRF.eval p I k (PRF.funWord x) = PMF.pure (PRF.funWord (F k x)))
    (session : Wd → BitString p.inLen → PMF Wd) (sim : BitString p.inLen → BitString p.outLen → PMF Wd)
    (d N : ℕ) (hm : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x, fits N (session k x))
    (hs : ∀ k ∈ (uniformWord p.keyLen).support, ∀ x, localBits d (session k x) (sim x (F k x)))
    (header : View u p.outLen → Wd) (S H A : Machine)
    (hS : ∀ x y, S.run (encodeTuple [PRF.funWord x,PRF.funWord y]) = sim x y)
    (hH : ∀ z : Index u v → BitString p.outLen,H.run (IntersectionBatch.flat z) =
      PMF.pure (header (IntersectionTagView.view overlap z))) :
    let W := max N S.time
    |accept (protocol p ids overlap F session (framed header) A) -
      accept (decision (render (framed header)) A (simulator v p.outLen overlap (ids ∘ Sum.inl)
        (fun x y => extendTrace (sim x y))))| ≤
        u*delta d W (2*H.time+1+u*(2*W+1)) A +
        Real.sqrt ((prfFactor p ids hi S H : ℝ)*A.cost / 2^p.secBits) := by
  exact client p I hprf ids hi overlap F eval session sim d N hm hs header S H A hS hH
