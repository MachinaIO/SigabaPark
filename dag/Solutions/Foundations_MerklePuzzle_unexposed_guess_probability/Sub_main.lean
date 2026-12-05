import Definitions.Def_Foundations_MerklePuzzleGuessBound

open Foundations MerklePuzzleGuessBound MerklePuzzleSecretView MerklePuzzleAdaptive MerklePuzzleTranscript PermutationDomains

theorem solution
    {K M I : Type} [Fintype K] [Fintype M] [Fintype I]
    [DecidableEq K] [DecidableEq M] [DecidableEq I] [Nonempty K] [Nonempty M]
    (zero : M) (label : I → M) (perm : Equiv.Perm I) (j : I)
    (ask : Public I M → Ask K M) (Q : ℕ) (guess : View K I M → M) :
    let D := Cslib.Probability.PMF.uniformOfFintype (Sample K M I)
    let look := obs zero label perm j ask Q
    ((Fintype.card M - (1+Fintype.card I+Q) : ℕ) : ENNReal) *
      D.toOuterMeasure {s | let v := look s
                            guess v ∉ exposed zero label v ∧ s.2 (perm j)=guess v} ≤ 1 := by
  exact unexposed_bound zero label perm j ask Q guess
