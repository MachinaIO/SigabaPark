import Definitions.Def_Foundations_BonehBoyenTargetKey

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.TargetKey
open SigabaNeo SigabaNeo.Tape.Prog Cslib PuncturedPoints
open ShamirRoot RSAHashWires RSAHashStages

theorem solution (P : CP) (H k s : ℕ) (κ : F P) (I : Impl KDF.sig) (ind : independent P H k I)
    (wd : KDF.WellDefined (par P H k) I) (secure : KDF.SecureKDF (par P H k) I)
    (budget : 2^s*overhead P H k≤2^H) (A : Machine) :
    IndistBits s A.cost (A.acceptProb (KDF.challenge (GraphKDF.params P H k κ) I false))
      (A.acceptProb (KDF.challenge (GraphKDF.params P H k κ) I true)) :=
  Foundations.BonehBoyen.TargetKey.bits P H k s κ I ind wd secure budget A
