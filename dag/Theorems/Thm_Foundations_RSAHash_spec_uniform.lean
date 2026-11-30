import Definitions.Def_Foundations_Impl_RSAHashFull

open SigabaNeo Foundations Foundations.RSATDF Foundations.RSAHashBridge Foundations.RSAHashReduction Foundations.RSAHashFull

theorem Foundations.RSAHash.spec_uniform : ∃ C : ℕ, ∀ {rp : RSA.Params} {bs : Finset ℕ} {B sec T k : ℕ} {fb : ℕ×ℕ},
    RSA.Admissible rp → bs.card≤3*rp.primeBits → MRBasesNZ rp.primeBits bs →
    (∀ z∈bs,z<2^(2*rp.primeBits)) → fb∈RSA.primePairs rp.primeBits rp.e →
    rp.e.Prime → 3<B → 2^B≤rp.e →
    (2:ℝ)^(sec+3)*lengthFactor rp B sec ≤ 2^k →
    (2:ℝ)^(sec+1)*defect rp T ≤ 1 →
    Spec (Foundations.CRHash (RSAHashWords.params (low rp) B sec)) rsaRegistry
      (submission rp B sec (RSAHashSetupMachine.machine rp bs T fb)
        (RSAHashSetupMachine.budget rp T+C*(low rp+B+sec+rp.e.size+1)^4) k) := by
  sorry
