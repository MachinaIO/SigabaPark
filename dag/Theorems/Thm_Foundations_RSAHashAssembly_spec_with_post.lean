import Definitions.Def_Foundations_Impl_RSAHashAssembly

open SigabaNeo Foundations Foundations.RSATDF Foundations.RSAHashReduction Foundations.RSAHashBridge Foundations.RSAHashAssembly

theorem Foundations.RSAHashAssembly.spec_with_post : ∃ C : ℕ, ∀ {rp : RSA.Params} {bs : Finset ℕ} {B sec T k : ℕ} {fb : ℕ×ℕ} {Q : Machine},
    RSA.Admissible rp → bs.card≤3*rp.primeBits → MRBasesNZ rp.primeBits bs →
    (∀ b∈bs,b<2^(2*rp.primeBits)) → fb∈RSA.primePairs rp.primeBits rp.e →
    rp.e.Prime → 2^B≤rp.e → Post rp B Q →
    (2:ℝ)^sec*(4*Carry.carryFactor (front rp B sec) Q (cap rp B sec)+2^k*defect rp T)≤2^k →
    Spec (Foundations.CRHash (RSAHashWords.params (low rp) B sec)) rsaRegistry
      (submission rp B sec (RSAHashSetupMachine.machine rp bs T fb)
        (RSAHashSetupMachine.budget rp T+C*(low rp+B+sec+rp.e.size+1)^4) k) := by
  sorry
