import Definitions.Def_Foundations_NonceMaskReduction

open Foundations SigabaNeo Cslib Foundations.NonceMaskReduction

theorem solution (s : ℕ) (F : PRF.Params) (E : Cipher.Params)
    (J : Impl Cipher.sig) (b : Bool) (A : Machine 1) :
    let p := NonceDerivedCipher.params s F E
    let enc := localCipher E J
    ProbOracleComp.IsQueryBounded (translate p b enc (A.machine.runOracle A.time (NonceCipher.paramsWord p)) []) A.time ∧
      ∀ law, experiment p b enc law A = NonceDerivedCipher.hybrid s F E J law b A := by
  exact ⟨calls _ _ _ (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1 [],fun law => derived _ _ _ _ law b A⟩
