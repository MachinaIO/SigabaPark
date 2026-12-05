import Definitions.Def_Foundations_Impl_NaorReduction

open SigabaNeo Foundations NaorCommitment

theorem solution (p : PRG.Params) (sec : ℕ) (G : List Bool → List Bool)
    (I : Impl Commitment.sig) (g : Impl PRG.sig) (h : Laws sec p.seedLen p.outLen G I)
    (hg : ∀ s, s.length = p.seedLen → PRG.gen p g s = PMF.pure (G s))
    (hs : PRG.Secure p g) (hl : 2^(sec+2)*Reduction.factor p sec ≤ 2^p.secBits) :
    Commitment.Hiding (params sec) I := by
  exact Reduction.secureHiding h hg hs hl
