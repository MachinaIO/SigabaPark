import Definitions.Def_Foundations_BonehBoyenProductBound

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.ProductBound
open SigabaNeo Cslib PuncturedPoints
open RSAHashStages RSAHashWires ShamirRoot
open scoped ENNReal

theorem solution (P : CP) (H k : ℕ) (κ : F P) (E : Evaluator P.val) (I : Impl KDF.sig)
    (wd : KDF.WellDefined (SelectiveKDF.params P H k) I)
    (secure : KDF.SecureKDF (SelectiveKDF.params P H k) I) (A : Machine) :
    IndistBits H (P.val.q^2*(stage P H k κ E A).bound)
      (A.acceptProb (KDF.challenge (GraphKDF.params P H k κ) I false))
      (A.acceptProb (KDF.challenge (GraphKDF.params P H k κ) I true)) :=
  Foundations.BonehBoyen.ProductBound.bits P H k κ E I wd secure A
