import Definitions.Def_Foundations_EncryptThenSignTight

open Foundations Foundations.EncryptThenSignTight Cslib EncryptThenSignIntegrity EncryptThenSignStop EncryptThenSignFair

theorem solution (K : Keys) (A : ProbOracleComp Answer Bool) :
    |realOne K false A - realOne K true A| ≤
      |ccaOne K false (monitor K A []) - ccaOne K true (monitor K A [])| + success K A := by
  exact Foundations.EncryptThenSignTight.security K A
