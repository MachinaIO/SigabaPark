import Definitions.Def_Foundations_ThresholdBLSGroupTape

open Foundations
open Foundations.ThresholdBLSGroupTape
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib RSAHashWires RSAHashStages ShamirRoot MerkleBounds

theorem solution {N : ℕ} (counts : Fin N → ℕ) (w : ℕ)
    (ss : ThresholdBLSSelection.Row counts → W) (hw : ∀ i,(ss i).length=w) :
    let blocks := List.ofFn (fun i : Fin N => List.ofFn (fun j : Fin (counts i) => ss ⟨i,j⟩))
    (machine w (List.ofFn counts)).M.run (encodeTuple [(blocks.map encodeTuple).flatten])=
      PMF.pure (ThresholdBLSSelection.grouped counts ss) := by
  apply Foundations.ThresholdBLSGroupTape.grouped <;> assumption
