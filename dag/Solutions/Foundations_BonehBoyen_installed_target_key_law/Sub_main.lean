import Definitions.Def_Foundations_BonehBoyenTargetKey

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.TargetKey
open SigabaNeo SigabaNeo.Tape.Prog Cslib PuncturedPoints
open ShamirRoot RSAHashWires RSAHashStages

theorem solution (P : CP) (H k : ℕ) (J : Impl KDF.sig) : independent P H k (install P H k J) :=
  Foundations.BonehBoyen.TargetKey.installed P H k J
