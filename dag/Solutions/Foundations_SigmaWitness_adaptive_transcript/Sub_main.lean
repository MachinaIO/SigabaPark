import Definitions.Def_Foundations_Sigma

open Foundations SigabaNeo

theorem solution
    (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (impl : Impl SigmaProtocol.sig)
    (hs : SigmaProtocol.SpecialHVZK R p impl) (y : R.Y) (x x' : R.X)
    (hx : R.rel x y) (hx' : R.rel x' y)
    (challenge : List Bool → List Bool) (hlen : ∀ t, SigmaProtocol.IsChal p (challenge t)) :
    ((SigmaProtocol.commit p impl x y).bind fun ts =>
      (SigmaProtocol.respond p impl x y ts.2 (challenge ts.1)).map fun z => (ts.1, z)) =
    ((SigmaProtocol.commit p impl x' y).bind fun ts =>
      (SigmaProtocol.respond p impl x' y ts.2 (challenge ts.1)).map fun z => (ts.1, z)) := by
  classical
  ext ⟨t, z⟩
  have diagonal (w : R.X) :
      ((SigmaProtocol.commit p impl w y).bind fun ts =>
        (SigmaProtocol.respond p impl w y ts.2 (challenge ts.1)).map
          fun u => (ts.1, u)) (t,z) =
        SigmaProtocol.honestGiven p impl w y (challenge t) (t,z) := by
    unfold SigmaProtocol.honestGiven
    rw [PMF.bind_apply, PMF.bind_apply]
    apply tsum_congr
    intro ts
    by_cases h : ts.1 = t
    · simp [h]
    · simp [PMF.map_apply, Ne.symm h]
  rw [diagonal x, diagonal x', ← hs.2 x y hx _ (hlen t), ← hs.2 x' y hx' _ (hlen t)]
