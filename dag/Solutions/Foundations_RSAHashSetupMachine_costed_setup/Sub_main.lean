import Definitions.Def_Foundations_Impl_RSAHashSetupCost

open SigabaNeo Foundations Foundations.RSAHashSetupMachine

theorem solution (rp : RSA.Params) (bs : Finset ℕ) (T : ℕ) (fb : ℕ×ℕ)
    (ha : RSA.Admissible rp) (hc : bs.card≤3*rp.primeBits) :
    (machine rp bs T fb).cost ≤ budget rp T := by
  exact cost rp bs T fb ha hc
