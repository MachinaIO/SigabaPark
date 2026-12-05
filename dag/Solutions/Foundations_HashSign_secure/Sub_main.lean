import Definitions.Def_Foundations_Impl_HashSign

open SigabaNeo Foundations

open SigabaNeo Foundations

theorem Foundations.HashSign.secure (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)
    (s : Impl Signature.sig) (hI : Impl CRHash.sig) (impl : Impl Signature.sig)
    (h : HashSign.IsHashSignImpl secBits pS pH s hI impl) (hwd : CRHash.WellDefined pH hI)
    (hd : HashSign.DigestIsMsg pS pH) :
    (Signature.Correct pS s → Signature.Correct (HashSign.params secBits pH) impl) ∧
    (∀ (A BS : Machine 1) (BH : Machine), HashSign.SReductionLaw secBits pS pH s hI A BS →
      HashSign.HReductionLaw secBits pS pH s hI A BH →
      prob (Signature.forgeExp (HashSign.params secBits pH) impl none A)
          (Signature.Wins (HashSign.params secBits pH)) ≤
        prob (Signature.forgeExp pS s none BS) (Signature.Wins pS) +
          prob (CRHash.crExp pH hI BH) (fun w => w = true)) ∧
    (∀ RS RH : ℕ, (∀ A : Machine 1, ∃ BS : Machine 1, ∃ BH : Machine,
        HashSign.SReductionLaw secBits pS pH s hI A BS ∧
          HashSign.HReductionLaw secBits pS pH s hI A BH ∧
          BS.cost ≤ RS * A.cost ∧ BH.cost ≤ RH * A.cost) →
      Signature.Secure pS s → CRHash.CollisionResistant pH hI →
      2 ^ (secBits + 1) * RS ≤ 2 ^ pS.secBits → 2 ^ (secBits + 1) * RH ≤ 2 ^ pH.secBits →
      Signature.Secure (HashSign.params secBits pH) impl) := by
  exact ⟨fun hC => HashSign.correct_of_isHashSignImpl h hwd hd hC,
    fun A BS BH hBS hBH => HashSign.advantage_le h hwd hd A BS BH hBS hBH,
    fun RS RH hred hS hH hRS hRH => HashSign.secure_of_reductions h hwd hd hS hH RS RH hRS hRH hred⟩
