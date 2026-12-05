import Definitions.Def_Foundations_PrimeShamirReplicatedTape

open SigabaNeo SigabaNeo.Tape.Prog Foundations.PrimeShamirReplicatedTape

theorem solution :
    ∃ K : ℕ, ∀ w n : ℕ,
      (dealer w (n+1)).cost + (recover w n).cost ≤ K*((n+1)*(2*w+1))^4 ∧
      ∀ x : List Bool, x.length=w →
        (dealer w (n+1)).run x=PMF.pure (encodeTuple (List.replicate (n+1) x)) ∧
        (recover w n).run (encodeTuple (List.replicate (n+1) x))=PMF.pure x := by
  refine ⟨200000000000000,fun w n => ⟨cost w n,fun x hx => ⟨deal _ _ _ hx,?_⟩⟩⟩
  rw [List.replicate_succ]
  exact reconstruct w n x _ hx (encoded_length w n x hx)
