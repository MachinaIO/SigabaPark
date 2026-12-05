import Definitions.Def_Foundations_Impl_RSAHashPost

open SigabaNeo Foundations Foundations.RSATDF Foundations.RSAHashPost

theorem solution (rp : RSA.Params) (bs : Finset ℕ) (B : ℕ) (ha : RSA.Admissible rp)
    (hg : MRBasesNZ rp.primeBits bs) (hlt : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hB : 0<B) (he : rp.e.Prime) (hbe : 2^B≤rp.e) :
    RSAHashPostInput.Numeric rp B (algorithm rp bs B).M := by
  exact law rp bs B ha hg hlt hB he hbe
