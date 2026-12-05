import Definitions.Def_Foundations_IDNamedOutput

open SigabaNeo Cslib Foundations Foundations.IDNamedOutput Foundations.IDResumeRegisters Foundations.IDChronologicalNomination Foundations.IDHostCircuit

/-- Native nomination agrees with slot and chronological order -/
theorem Foundations.IDNamedOutput.selection_order {r h : ℕ} (keep : W → W) (s : IDSessionResume.State r h) (len : s.2.length≤r) :
    value (word s) r=pick keep s := by
  sorry
