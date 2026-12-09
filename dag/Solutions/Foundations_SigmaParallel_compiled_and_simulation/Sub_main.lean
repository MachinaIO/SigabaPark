import Definitions.Def_Foundations_SigmaParallel

open SigabaNeo Foundations Cslib Foundations.SigmaParallel
open scoped ENNReal

/-- For fixed branch inputs containing the shared challenge, the parallel simulation machine incurs the sum of the component errors. -/
theorem solution (u v r s : ℕ) (M N : Machine) (x y : W) (hx : x.length=u) (hy : y.length=v)
    (hr : ∀ a∈(M.run x).support,a.length=r) (hs : ∀ b∈(N.run y).support,b.length=s)
    (realL realR : PMF W) (δ ε : ℝ≥0∞)
    (hl : IDTranscriptError.Close realL (M.run x) δ) (hq : IDTranscriptError.Close realR (N.run y) ε) :
    IDTranscriptError.Close (SigmaCompose.pair realL realR (fun a b => encodeTuple [a,b]))
      ((parallel u v r s M N).M.run (encodeTuple [x,y])) (δ+ε) := by
  exact simulation u v r s M N x y hx hy hr hs realL realR δ ε hl hq
