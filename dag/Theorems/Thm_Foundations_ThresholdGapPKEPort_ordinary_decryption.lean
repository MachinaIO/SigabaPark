import Definitions.Def_Foundations_ThresholdGapPKEPort

open Foundations
open Foundations.ThresholdGapPKEPort
open SigabaNeo Cslib ThresholdGapRoster GenericThresholdDecC GenericThresholdDecC.Adaptive
variable {N : ℕ}
open Foundations.ThresholdGapPKEPort

theorem Foundations.ThresholdGapPKEPort.ordinary_decryption {α : Type} (t : ℕ) (L : Finset (Fin N)) (tag : Word)
    (host : Fin 2 × Word → StateT (List Word) PMF Word) (mem : List Word) (f : Q N Word Word → PMF Word)
    (op : Q N Word Word → ProbOracleComp Base Word)
    (law : ∀ z,ProbOracleComp.runWith host (op z) mem=(f z).map (fun w => (w,mem)))
    (A : Program N Word Word Word α) (s : Finset (Fin N)) :
    ProbOracleComp.runWith host (adapt t L tag op A s) mem=
      (ProbOracleComp.runWith (oracle t L tag [] f) A s).map (fun z => (z,mem)) := by
  sorry
