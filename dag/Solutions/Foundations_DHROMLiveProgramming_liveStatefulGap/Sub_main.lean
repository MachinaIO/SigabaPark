import Definitions.Def_Foundations_DHROMLiveProgramming

open Foundations DHROMLiveProgramming
open SigabaNeo Cslib ROM DHROMDecisionHash
open Foundations.DHROMLiveProgramming

/-- The mixed ROM programming gap is bounded by the probability of querying the programmed coordinate even with interleaved stateful decision queries. -/
theorem solution {k : ℕ} {U : Type} (h : ROM.Params) (O : Fin k × Word → StateT U PMF Word)
    (x y input : Word) (room : x.length≤h.maxInput) (A : Machine (k+1)) (u : U) :
    let N := host (ROM.hash h true) O
    |(((A.runWith N input (empty,u)).map Prod.fst) [true]).toReal -
     (((A.runWith N input (install empty x y,u)).map Prod.fst) [true]).toReal| ≤
      prob (A.runWith N input (empty,u)) (fun r => x∈r.2.1.publicLog) := by
  exact DHROMLiveProgramming.gap h O x y input room A u
