import Definitions.Def_Foundations_CMACRawTape

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib EncodedPRFForward
open Foundations.CMACRawTape

theorem solution {σ : Type} (n : ℕ) (hn : 0<n) (k : Bool → W) (A : Machine 1) (L : ℕ)
    (O : Fin 1 × W → StateT σ PMF W) (size : ∀ q u, ∀ z ∈ (O (0,code n k q) u).support,z.1.length ≤ L)
    (x : W) (s : σ) :
    let P := program n A.time k
    (reduction P A (A.time+n) L).cost ≤ factor P A.time (A.time+n) L * A.cost ∧
    (reduction P A (A.time+n) L).runWith O x s =
      (A.runWith (joined O (code n k)) x ((),s)).map fun z => (z.1,z.2.2) := by
  exact Foundations.CMACRawTape.forwarding n hn k A L O size x s
