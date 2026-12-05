import Definitions.Def_Foundations_MerklePuzzleSecretView

open Foundations MerklePuzzleTranscript MerklePuzzleAdaptive MerklePuzzleSecretView PermutationDomains

theorem solution
    {K M I : Type} [Fintype K] [Fintype M] [Fintype I]
    [DecidableEq K] [DecidableEq M] [DecidableEq I] [Nonempty K] [Nonempty M]
    (zero : M) (label : I → M) (perm : Equiv.Perm I) (j : I)
    (ask : Public I M → Ask K M) (Q : ℕ) (v : View K I M) (guess : M)
    (hg : guess ∉ exposed zero label v) :
    let D := Cslib.Probability.PMF.uniformOfFintype (Sample K M I)
    let look := obs zero label perm j ask Q
    ((Fintype.card M - (1+Fintype.card I+v.2.length) : ℕ) : ENNReal) *
      D.toOuterMeasure {w | look w=v ∧ w.2 (perm j)=guess} ≤ D.toOuterMeasure {w | look w=v} := by
  intro D look
  refine (mul_le_mul' (Nat.cast_le.mpr (unseen_card zero label v)) le_rfl).trans ?_
  apply sum_fibres_le D look (fun w => w.2 (perm j)) v (exposed zero label v)ᶜ guess
  intro b hb
  exact equal_mass zero label perm j ask Q v guess b ((unexposed ..).1 hg)
    ((unexposed ..).1 (Finset.mem_compl.mp hb))
