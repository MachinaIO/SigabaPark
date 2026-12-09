import Definitions.Def_Foundations_FSTripleNormalize

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM GlueP ElGamalM GGMHM
open Foundations.FSTripleNormalize

theorem Foundations.FSTripleNormalize.reduction_uniform  (n : ℕ) (w : W) (len : w.length≤n) :
    (FSTripleNormalize.machine n).run w=PMF.pure (encodeTuple (decodeTuple 3 w)) := by sorry
