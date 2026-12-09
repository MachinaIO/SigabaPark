import Definitions.Def_Foundations_MultiKeyProgramHybrid

open Foundations SigabaNeo Cslib Foundations.MultiKeyChallenge Foundations.MultiKeyProgramHybrid

theorem Foundations.MultiKeyProgramHybrid.fixed_index (p : Cipher.Params) (I : Impl Cipher.sig) (P : Program Word) (Q : ℕ) (hQ : 0<Q)
    (hp : ProbOracleComp.IsQueryBounded P Q) :
    ∃ j : Fin Q, |outputsOne (localGame p I P false)-outputsOne (localGame p I P true)| ≤
      Q*|outputsOne (oneGame p I P Q j false)-outputsOne (oneGame p I P Q j true)| := by
  sorry
