import Definitions.Def_Foundations_RejectionBudget

open SigabaNeo Foundations Foundations.RejectionTape

theorem Foundations.RejectionTape.decrypt_handler {σ : Type}
    (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) (W n B : ℕ)
    (cs : List (List Bool)) (q : List Bool) (hn : cs.length ≤ n)
    (hw : ∀ c ∈ cs, c.length < W) (hq : q.length ≤ B) (hl : (encodeTuple cs).length ≤ B) :
    let H := routine W n B
    Relay.FwdRuns O H (Inline.layout (m := 3) q [] (encodeTuple cs))
        (fun u => PMF.pure (Inline.layout q (RejectionRouter.rejectWord cs q) (encodeTuple cs),u)) ∧
      H.time = clock W n B ∧ Fintype.card H.State ≤ 60*(n*(8*W+8)+15) := by
  sorry
