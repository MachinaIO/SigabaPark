import Definitions.Def_Foundations_SealedTagExtraction

open Foundations
open SigabaNeo Tape Tape.Prog GlueP ElGamalM GGMHM
open Foundations.SealedTagExtraction

theorem solution :
    ∃ K : ℕ, K = GGMHM.KM ∧ ∀ (n t : ℕ) (u pad : W) (hu : u.length≤n) (hp : pad.length≤n),
        (machine n t).run (encodeTuple [u,pad]) =
      PMF.pure (encodeTuple [(candidate t u pad).1,(candidate t u pad).2]) ∧ (machine n t).cost ≤ K*(128*(n+t+1))^2 := by
  exact ⟨_,rfl,fun n t u pad hu hp => ⟨law n t u pad hu hp,cost n t⟩⟩
