import Definitions.Def_Foundations_RSARevealSelected

open Foundations Foundations.RSARevealSelected SigabaNeo

theorem solution (w : ℕ) (ms : List Bool) (idx v n y : W) (rs : List W) (hi : idx.length ≤ ms.length)
    (wv : v.length=w) (wn : n.length=w) (wy : y.length=w) (len : rs.length=ms.length) (width : ∀ a∈rs,a.length=w) :
    (selector w ms).run (raw idx v n y rs)=PMF.pure (choose w 0 idx n y v rs ms) := by
  exact Foundations.RSARevealSelected.selected w ms idx v n y rs hi wv wn wy len width
