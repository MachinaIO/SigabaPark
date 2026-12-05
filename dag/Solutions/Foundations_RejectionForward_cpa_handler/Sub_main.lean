import Definitions.Def_Foundations_RejectionBudget

open SigabaNeo Foundations Foundations.RejectionForward

theorem solution {σ : Type}
    (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) (Q L B : ℕ)
    (q : List Bool) (cs : List (List Bool)) (hq : q.length ≤ Q)
    (hl : (encodeTuple cs).length ≤ B) (hc : ∀ u, ∀ r ∈ (O (0,q) u).support, r.1.length ≤ L) :
    let H := routine Q L B
    Relay.FwdRuns O H (Inline.layout (m := 3) q [] (encodeTuple cs))
        (fun u => (O (0,q) u).map fun r => (Inline.layout q r.1 (encodeTuple (r.1 :: cs)),r.2)) ∧
      H.time ≤ work (prepCount Q L) (cap Q L B) + MRoutine.queryTime Q L +
        work (saveCount L B) (cap Q L B) ∧
      Fintype.card H.State ≤ 60*(prepCount Q L + saveCount L B)+12 := by
  exact ⟨realizes O Q L B q cs hq hl hc,resources Q L B⟩
