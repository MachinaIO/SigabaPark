import Definitions.Def_Foundations_FinalBlockMaskTape

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib EncodedPRFForward
open Foundations.FinalBlockMaskTape

theorem solution {σ : Type} (k : W) (A : Machine 1) (L : ℕ)
    (O : Fin 1 × W → StateT σ PMF W) (size : ∀ q u, ∀ z ∈ (O (0,code k q) u).support,z.1.length ≤ L)
    (x : W) (s : σ) :
    let P := program A.time k
    (reduction P A A.time L).cost ≤ factor P A.time A.time L * A.cost ∧
    (reduction P A A.time L).runWith O x s =
      (A.runWith (joined O (code k)) x ((),s)).map fun z => (z.1,z.2.2) := by
  exact Foundations.FinalBlockMaskTape.forwarding k A L O size x s
