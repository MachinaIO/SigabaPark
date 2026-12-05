import Definitions.Def_Foundations_Impl_RSAHashSetupCost

set_option maxHeartbeats 1600000

namespace Foundations.RSAHashAssembly
open SigabaNeo RSAHashReduction RSAHashBridge RSATDF

noncomputable def front (rp : RSA.Params) (B sec : ℕ) :=
  RSAHashCarry.mach (RSAHashCarry.source rp) (RSAHashCarry.target rp B sec) (2*rp.primeBits)

def cap (rp : RSA.Params) (B sec : ℕ) :=
  RSAHashCarry.outCap (RSAHashCarry.target rp B sec) (2*rp.primeBits)

private theorem widen {rp : RSA.Params} {B sec k N N' : ℕ} {G : Machine} (h : N≤N')
    (hs : Spec (Foundations.CRHash (RSAHashWords.params (low rp) B sec)) rsaRegistry
      (submission rp B sec G N k)) :
    Spec (Foundations.CRHash (RSAHashWords.params (low rp) B sec)) rsaRegistry
      (submission rp B sec G N' k) := ⟨hs.1,hs.2.trans h⟩

theorem spec : ∃ C : ℕ, ∀ {rp : RSA.Params} {bs : Finset ℕ} {B sec T k : ℕ} {fb : ℕ×ℕ} {Q : Machine},
    RSA.Admissible rp → bs.card≤3*rp.primeBits → MRBasesNZ rp.primeBits bs →
    (∀ b∈bs,b<2^(2*rp.primeBits)) → fb∈RSA.primePairs rp.primeBits rp.e →
    rp.e.Prime → 2^B≤rp.e → Post rp B Q →
    (2:ℝ)^sec*(4*Carry.carryFactor (front rp B sec) Q (cap rp B sec)+2^k*defect rp T)≤2^k →
    Spec (Foundations.CRHash (RSAHashWords.params (low rp) B sec)) rsaRegistry
      (submission rp B sec (RSAHashSetupMachine.machine rp bs T fb)
        (RSAHashSetupMachine.budget rp T+C*(low rp+B+sec+rp.e.size+1)^4) k) := by
  obtain ⟨C,hC⟩ := spec_of_machines
  refine ⟨C,fun {rp bs B sec T k fb Q} ha hc hg hlt hfb he hb hQ hk => ?_⟩
  have hs := hC (rp:=rp) (B:=B) (sec:=sec) (T:=T) (fb:=fb) (k:=k)
    (G:=RSAHashSetupMachine.machine rp bs T fb) (P:=front rp B sec) (cap:=cap rp B sec) (Q:=Q)
    (Gen.width_facts rp ha).1 hfb he hb
    (show Setup rp B sec T fb _ from RSAHashSetupMachine.law rp bs T fb hg hlt ha hfb _)
    (RSAHashCarry.pre rp B sec) hQ hk
  exact widen (Nat.add_le_add_right (RSAHashSetupMachine.cost rp bs T fb ha hc) _) hs

end Foundations.RSAHashAssembly
