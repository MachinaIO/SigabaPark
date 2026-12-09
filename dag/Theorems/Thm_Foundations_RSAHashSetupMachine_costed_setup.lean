import Definitions.Def_Foundations_Impl_RSAHashSetupCost

open SigabaNeo Foundations Foundations.RSAHashSetupMachine

theorem Foundations.RSAHashSetupMachine.costed_setup (rp : RSA.Params) (bs : Finset ℕ) (T : ℕ) (fb : ℕ×ℕ)
    (ha : RSA.Admissible rp) (hc : bs.card≤3*rp.primeBits) :
    (machine rp bs T fb).cost ≤ budget rp T := by
  sorry
