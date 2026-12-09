import Definitions.Def_Foundations_Impl_NaorReduction

open SigabaNeo Foundations NaorCommitment

theorem solution (R : Registry) (p : PRG.Params) (sec : ℕ)
    (g : Tapes.Generator p.seedLen p.outLen) (hs : PRG.Secure p (Tapes.source p g))
    (hl : 2^(sec+2)*Reduction.factor p sec ≤ 2^p.secBits)
    (hb : sec+2*p.seedLen ≤ p.outLen) :
    Spec (Commitment (params sec)) R (Reduction.submission g sec R) := by
  exact Reduction.spec R p sec g (Tapes.source p g) (Tapes.source_eval p g) hs hl hb
