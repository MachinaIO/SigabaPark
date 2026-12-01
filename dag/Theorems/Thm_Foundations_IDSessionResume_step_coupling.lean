import Definitions.Def_Foundations_IDSessionResume

open SigabaNeo Cslib Foundations Foundations.IDSessionResume Foundations.IDNamedFork

/-- Every source request consumes one position of the presampled transcript stream. Only a fresh commitment appends a chronological commitment/challenge pair. The state records that pair even if the slot is closed later. -/
theorem Foundations.IDSessionResume.step_coupling {r h : ℕ} (good : W → W → W → Prop) (q : Fin 4 × W) (s : State r h) :
    step good q s = arrange <$> ((OracleComp.interpret (m:=StateT _ (OracleComp _)) record
      (IDSingleChallenge.lowerStep good q s.1)).run s.2) := by
  sorry
