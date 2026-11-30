import Definitions.Def_Foundations_PrimeShamirReplicatedTape

open SigabaNeo SigabaNeo.Tape.Prog Foundations.PrimeShamirReplicatedTape

theorem Foundations.PrimeShamirReplicatedTape.implementation_uniform :
    ∃ K : ℕ, ∀ w n : ℕ,
      (dealer w (n+1)).cost + (recover w n).cost ≤ K*((n+1)*(2*w+1))^4 ∧
      ∀ x : List Bool, x.length=w →
        (dealer w (n+1)).run x=PMF.pure (encodeTuple (List.replicate (n+1) x)) ∧
        (recover w n).run (encodeTuple (List.replicate (n+1) x))=PMF.pure x := by
  sorry
