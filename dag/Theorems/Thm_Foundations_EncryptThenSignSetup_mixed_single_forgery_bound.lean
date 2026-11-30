import Definitions.Def_Foundations_EncryptThenSignSetup

open Foundations Foundations.EncryptThenSignSetup Cslib EncryptThenSignIntegrity
open Foundations.EncryptThenSignStop (Answer)
variable {State : Type}

theorem Foundations.EncryptThenSignSetup.mixed_single_forgery_bound (setup : PMF (Keys × State)) (A : State → ProbOracleComp Answer Bool) :
    let real := fun b => mass setup (fun z => realGame z.1 b (A z.2))
    let cca := fun b => mass setup (fun z => ccaGame z.1 b (A z.2))
    |real false-real true| ≤ |cca false-cca true| + mass setup (fun z => single z.1 (A z.2)) := by
  sorry
