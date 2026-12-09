import Definitions.Def_Foundations_BonehBoyenHybridBudget

namespace Foundations.BonehBoyen.HybridBudget
open SigabaNeo Cslib Pairing PuncturedPoints

theorem _root_.Foundations.BonehBoyen.general_kdf_five_hybrid_budget (P : CP) (H G k : ℕ) (κ : F P) (E : Evaluator P.val) (I : Impl KDF.sig)
    (wd : KDF.WellDefined (SelectiveKDF.params P H k) I)
    (kdf : KDF.SecureKDF (SelectiveKDF.params P H k) I) (dh : dbdh.HardAt P.val G)
    (bd : 2^H*DBDHWrapper.loss P.val≤2^G) (p : Cipher.Params) (C : Impl Cipher.sig)
    (cipher : Cipher.SemanticallySecure p C) (hs : H=p.secBits) (A B : Bool → Machine) (M : Machine 1) :
    let D := HybridCosts.db P.val A
    let K := fun b f => (B b).acceptProb (KDF.challenge (GraphKDF.params P H k κ) I f)
    (2:ℝ)^H*(signed 1 1 D K (HybridCosts.ss p C M))^2≤
      (charge 1 1 (fun b => (A b).cost) (fun b => P.val.q^2*(ProductBound.stage P H k κ E (B b)).bound) M.cost:ℝ) := by sorry
end Foundations.BonehBoyen.HybridBudget
