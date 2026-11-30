import Definitions.Def_Foundations_Impl_Yao_Bits

open SigabaNeo Foundations

theorem Foundations.Yao.oblivious_of_reductionLaw (p : Garbling.Params) (k κ ι : ℕ)
    (F : List Bool → List Bool → List Bool) (g : Impl PRF.sig) (impl : Impl Garbling.sig)
    (hl : Yao.Laws p ι κ F impl) (hc : Yao.PRFComputes (Yao.prfParams k κ ι) g F)
    (hw : PRF.WellFormed (Yao.prfParams k κ ι) g) (hs : p.gates ≤ 2 ^ ι)
    (hsec : PRF.Secure (Yao.prfParams k κ ι) g) (c e : ℕ) (he : 1 ≤ e)
    (hred : ∀ A : Machine 1, ∀ (j : Fin (Yao.nW p)) (b : Bool), ∃ B : Machine 1,
      Yao.ReductionLaw p ι κ F k A B j b ∧ B.cost ≤ c * A.cost ^ e)
    (hpar : (2 : ℝ) ^ (p.secBits * e) * (4 * (Yao.nW p : ℝ) ^ 2 * c) ≤ 2 ^ k) :
    Garbling.Oblivious p impl := by
  sorry
