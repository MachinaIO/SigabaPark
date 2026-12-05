import Definitions.Def_Foundations_RejectionSelected

open SigabaNeo Foundations Foundations.RejectionSelected

theorem solution {σ : Type}
    (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) (b : Bool) (Q L B : ℕ)
    (m₀ m₁ : List Bool) (cs : List (List Bool)) (hq : (encodeTuple [m₀,m₁]).length ≤ Q)
    (hl : (encodeTuple cs).length ≤ B)
    (hc : ∀ u, ∀ r ∈ (O (0,if b then m₁ else m₀) u).support, r.1.length ≤ L) :
    let q := encodeTuple [m₀,m₁]
    let H := routine b Q L B
    Relay.FwdRuns O H (Inline.layout (m := 3) q [] (encodeTuple cs))
        (fun u => (O (0,if b then m₁ else m₀) u).map fun r =>
          (Inline.layout q r.1 (encodeTuple (r.1 :: cs)),r.2)) ∧
      H.time ≤ RejectionForward.work (prepBound Q L) (RejectionForward.cap Q L B) +
        MRoutine.queryTime Q L + RejectionForward.work (RejectionForward.saveCount L B)
          (RejectionForward.cap Q L B) ∧
      Fintype.card H.State ≤ 60*(prepBound Q L + RejectionForward.saveCount L B)+12 := by
  exact ⟨realizes O b Q L B m₀ m₁ cs hq hl hc,resources b Q L B⟩
