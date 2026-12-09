import Definitions.Def_Foundations_SealedTagExtraction

open Foundations
open SigabaNeo Tape Tape.Prog GlueP ElGamalM GGMHM
open Foundations.SealedTagExtraction

theorem Foundations.SealedTagExtraction.counter_pad_extraction :
    ∃ K : ℕ, K = GGMHM.KM ∧ ∀ (n t : ℕ) (u pad : W) (hu : u.length≤n) (hp : pad.length≤n),
        (machine n t).run (encodeTuple [u,pad]) =
      PMF.pure (encodeTuple [(candidate t u pad).1,(candidate t u pad).2]) ∧ (machine n t).cost ≤ K*(128*(n+t+1))^2 := by
  sorry
