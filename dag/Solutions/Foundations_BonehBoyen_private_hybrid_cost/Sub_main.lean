import Definitions.Def_Foundations_BonehBoyenHybridCosts

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.HybridCosts
open SigabaNeo Cslib Pairing PuncturedPoints

theorem solution (P : CP) (H G k s Q : ℕ) (I : Impl KDF.sig)
    (wd : KDF.WellDefined (BonehFranklin.KDFHybrid.params P H k) I)
    (kdf : KDF.SecureKDF (BonehFranklin.KDFHybrid.params P H k) I)
    (dh : dbdh.HardAt P.val G) (bd : 2^s*DBDHWrapper.loss P.val≤2^G)
    (bk : 2^s*BonehFranklin.KDFHybrid.costFactor P H k≤2^H)
    (p : Cipher.Params) (E : Impl Cipher.sig) (cipher : Cipher.SemanticallySecure p E) (hs : s=p.secBits)
    (A B : Bool → Machine) (M : Machine 1) :
    let K := fun b f => (B b).acceptProb (BonehFranklin.KDFHybrid.headerKey P H k I f)
    (2:ℝ)^s*(delta (Q+1) (db P.val A) K (ss p E M))^2 ≤ (charge (Q+1) A B M:ℝ) :=
  Foundations.BonehBoyen.HybridCosts.private_ibe P H G k s Q I wd kdf dh bd bk p E cipher hs A B M
