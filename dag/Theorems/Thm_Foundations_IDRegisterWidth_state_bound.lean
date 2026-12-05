import Definitions.Def_Foundations_IDRegisterWidth

open SigabaNeo Foundations Foundations.IDRegisterWidth Foundations.IDResumeRegisters Foundations.IDSessionSpace

/-- Uniform width of the persistent register word -/
theorem Foundations.IDRegisterWidth.state_bound {r h : ℕ} (T U : ℕ) (s : IDSessionResume.State r h) (hs : Inv T U s) :
    (word s).length≤cap r h T U := by
  sorry
