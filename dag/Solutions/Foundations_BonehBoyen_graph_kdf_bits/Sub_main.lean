import Definitions.Def_Foundations_BonehBoyenGraphKDF

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.GraphKDF
open SigabaNeo Cslib Pairing PuncturedPoints
open RSAHashStages RSAHashWires ShamirRoot

theorem solution (P : CP) (H k : ℕ) (κ : F P) (I : Impl KDF.sig)
    (secure : KDF.SecureKDF (params P H k κ) I) (A : Machine) :
    let D := fun b => (Probability.PMF.uniformOfFintype (F P)).bind fun r =>
      (SelectiveKDF.keyLaw P H k I b r (κ*r)).map fun z =>
        encodeTuple [KDF.paramsWord (SelectiveKDF.params P H k),header P κ r,z]
    IndistBits H A.cost (A.acceptProb (D false)) (A.acceptProb (D true)) :=
  Foundations.BonehBoyen.GraphKDF.bits P H k κ I secure A
