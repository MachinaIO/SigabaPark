import Definitions.Def_Foundations_Impl_Yao_Authentic

open SigabaNeo Foundations

theorem solution (p : Garbling.Params) (k κ ι : ℕ)
    (F : List Bool → List Bool → List Bool) (g : Impl PRF.sig) (impl : Impl Garbling.sig)
    (hl : Yao.Laws p ι κ F impl) (hc : Yao.PRFComputes (Yao.prfParams k κ ι) g F)
    (hw : PRF.WellFormed (Yao.prfParams k κ ι) g) (hs : p.gates < 2 ^ ι)
    (hsec : PRF.Secure (Yao.prfParams k κ ι) g) (c e : ℕ) (he : 1 ≤ e)
    (hred : ∀ A : Machine 1, ∀ j : Fin (Yao.nW p), ∃ B : Machine 1,
      Yao.AuthReductionLaw p ι κ F k A B j ∧ B.cost ≤ c * A.cost ^ e)
    (hpar : (2 : ℝ) ^ (p.secBits * (e + 1)) * (4 * (Yao.nW p : ℝ) ^ 2 * c) ≤ 2 ^ k)
    (hstat : (2 : ℝ) ^ p.secBits * (((Yao.nW p : ℝ) + 2) * p.outputs) ≤ 2 ^ κ) :
    Garbling.Authentic p impl :=
  Yao.authentic_of_reduction hl hc hw hs hsec c e he hred hpar hstat
