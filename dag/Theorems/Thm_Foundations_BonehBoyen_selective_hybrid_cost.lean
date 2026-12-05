import Definitions.Def_Foundations_BonehBoyenHybridCosts

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.HybridCosts
open SigabaNeo Cslib Pairing PuncturedPoints

theorem Foundations.BonehBoyen.selective_hybrid_cost (P : CP) (H G k s : ℕ) (κ : F P) (I : Impl KDF.sig)
    (wd : KDF.WellDefined (TargetKey.par P H k) I) (ind : TargetKey.independent P H k I)
    (kdf : KDF.SecureKDF (TargetKey.par P H k) I) (dh : dbdh.HardAt P.val G)
    (bd : 2^s*DBDHWrapper.loss P.val≤2^G) (bk : 2^s*TargetKey.overhead P H k≤2^H)
    (p : Cipher.Params) (E : Impl Cipher.sig) (cipher : Cipher.SemanticallySecure p E) (hs : s=p.secBits)
    (A B : Bool → Machine) (M : Machine 1) :
    let K := fun b f => (B b).acceptProb (KDF.challenge (GraphKDF.params P H k κ) I f)
    (2:ℝ)^s*(delta 1 (db P.val A) K (ss p E M))^2≤(charge 1 A B M:ℝ) := by sorry
