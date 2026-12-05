import Definitions.Def_Foundations_BonehFranklinKDFHybrid

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.KDFHybrid
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Pairing ROM
open RSAHashStages RSAHashWires ShamirRoot

theorem solution (P : CP) (H k s : ℕ) (I : SigabaNeo.Impl KDF.sig)
    (ix : Function.Injective (X P)) (iy : Function.Injective (Y P))
    (wd : KDF.WellDefined (params P H k) I) (secure : KDF.SecureKDF (params P H k) I)
    (budget : 2^s*costFactor P H k≤2^H) (A : Machine) :
    IndistBits s A.cost (A.acceptProb (headerKey P H k I false)) (A.acceptProb (headerKey P H k I true)) := by
  apply Foundations.BonehFranklin.KDFHybrid.bits <;> assumption
