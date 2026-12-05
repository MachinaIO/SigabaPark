import Definitions.Def_Foundations_EncryptThenSignStop

open Foundations Foundations.EncryptThenSignStop Cslib EncryptThenSignIntegrity

theorem solution (K : Keys) (A : ProbOracleComp Answer Bool) :
    |realOne K false A-realOne K true A| ≤
      |ccaOne K false A-ccaOne K true A| + forge K false A + forge K true A := by
  exact Foundations.EncryptThenSignStop.twoBits K A
