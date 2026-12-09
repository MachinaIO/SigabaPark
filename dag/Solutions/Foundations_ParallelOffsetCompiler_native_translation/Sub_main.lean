import Definitions.Def_Foundations_ParallelOffsetCompiler

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open SigabaNeo.Lattices.Algo
open ParallelOffsetMachine (W machine setup core post)
open ParallelOffsetRelay (word)
open Foundations.ParallelOffsetCompiler

theorem solution {σ : Type} (w p k R : ℕ) (A : Machine 1) (O : Fin 1 × W → StateT σ PMF W)
    (size : ∀ q u,∀ z ∈ (O (0,code w p k q) u).support,z.1.length≤R) (x : W) (u : σ) :
    let M := evaluator w p k
    (compiled w p k R A).cost ≤ KeyedMachineRelay.overhead M A.time M.time R*A.cost ∧
      (compiled w p k R A).runWith O x u =
        (A.runWith (EncodedPRFForward.joined O (code w p k)) x ((),u)).map (fun z => (z.1,z.2.2)) := by
  exact Foundations.ParallelOffsetCompiler.law w p k R A O size x u
