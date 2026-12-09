import Definitions.Def_Foundations_Impl_RSAHashAssembly
import Definitions.Def_Foundations_Impl_RSAHashPost

/-! # RSA-based collision-resistant compression
The source premise is all-residue RSA inversion. The carry-along cost is
bounded by fixed formulas for the challenge formatter, transcript decoder,
and arithmetic on the two winning messages. A successful collision recovers
the original preimage even when a message is a nonunit. The false-rejection
term decreases with the setup trial count, independently of the source level.
The numerical gate splits the target probability evenly between this defect
and the computational loss. An admissible pair gives two distinct good primes,
so sufficiently many trials meet the sampling gate. With lengths fixed,
sufficiently large source levels meet the computational gate. -/
namespace Foundations.RSAHashFull
open SigabaNeo RSAHashReduction RSAHashBridge RSATDF

noncomputable def lengthFactor (rp : RSA.Params) (B sec : ℕ) :=
  let w := 2*rp.primeBits
  let lo := low rp
  let p := RSAHashCarry.budget (RSAHashCarry.source rp) (RSAHashCarry.target rp B sec) w
  let q := 500000*RSAHashPostInput.bound lo B*(RSAHashPost.algorithm rp ∅ B).bound
  250000000000*p*q*Carry.onFirstFactor (RSAHashAssembly.cap rp B sec)

private theorem loss_le (rp : RSA.Params) (bs : Finset ℕ) (B sec : ℕ) :
    Carry.carryFactor (RSAHashAssembly.front rp B sec)
      (RSAHashPostInput.post rp B (RSAHashPost.algorithm rp bs B).M) (RSAHashAssembly.cap rp B sec) ≤
        lengthFactor rp B sec := by
  have hp := RSAHashCarry.cost (RSAHashCarry.source rp) (RSAHashCarry.target rp B sec) (2*rp.primeBits)
  have hq := RSAHashPostInput.post_cost rp B (RSAHashPost.algorithm rp bs B).M
  have hb : (RSAHashPost.algorithm rp bs B).M.cost ≤ (RSAHashPost.algorithm rp ∅ B).bound :=
    (RSAHashPost.algorithm rp bs B).cost
  unfold Carry.carryFactor lengthFactor
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp)
    (hq.trans (Nat.mul_le_mul_left _ hb)))

theorem spec : ∃ C : ℕ, ∀ {rp : RSA.Params} {bs : Finset ℕ} {B sec T k : ℕ} {fb : ℕ×ℕ},
    RSA.Admissible rp → bs.card≤3*rp.primeBits → MRBasesNZ rp.primeBits bs →
    (∀ z∈bs,z<2^(2*rp.primeBits)) → fb∈RSA.primePairs rp.primeBits rp.e →
    rp.e.Prime → 3<B → 2^B≤rp.e →
    (2:ℝ)^(sec+3)*lengthFactor rp B sec ≤ 2^k →
    (2:ℝ)^(sec+1)*defect rp T ≤ 1 →
    Spec (Foundations.CRHash (RSAHashWords.params (low rp) B sec)) rsaRegistry
      (submission rp B sec (RSAHashSetupMachine.machine rp bs T fb)
        (RSAHashSetupMachine.budget rp T+C*(low rp+B+sec+rp.e.size+1)^4) k) := by
  obtain ⟨C,hC⟩ := RSAHashAssembly.spec
  refine ⟨C,fun {rp bs B sec T k fb} ha hc hg hz hfb he hB heB hk hs => ?_⟩
  let Q := RSAHashPostInput.post rp B (RSAHashPost.algorithm rp bs B).M
  have hQ : Post rp B Q := RSAHashPostInput.post_law (Gen.width_facts rp ha).1
    (RSAHashPost.law rp bs B ha hg hz (by omega) he heB)
  apply hC ha hc hg hz hfb he heB hQ
  have loss : (Carry.carryFactor (RSAHashAssembly.front rp B sec) Q (RSAHashAssembly.cap rp B sec):ℝ)
      ≤ lengthFactor rp B sec := by exact_mod_cast loss_le rp bs B sec
  have h₁ := mul_le_mul_of_nonneg_left loss (by positivity : 0≤(2:ℝ)^sec*8)
  have h₂ := mul_le_mul_of_nonneg_left hs (by positivity : 0≤(2:ℝ)^k)
  rw [pow_add] at hk
  rw [pow_succ] at h₂
  nlinarith

end Foundations.RSAHashFull
