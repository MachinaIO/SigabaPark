import Definitions.Def_Foundations_FSIndexedSplice

open Foundations
open SigabaNeo Cslib ROM SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM GGMHM GlueP
open Foundations.FSIndexedSplice

theorem solution  (k ℓ n : ℕ) (idx old next : Word) (hi : idx.length≤k) (ho : old.length≤n) (hr : next.length≤n) :
    (FSIndexedSplice.machine k ℓ n).run (encodeTuple [idx,old,next])=
      PMF.pure (old.take (idx.length*ℓ)++next.drop (idx.length*ℓ)) := by
  apply FSIndexedSplice.law <;> assumption
