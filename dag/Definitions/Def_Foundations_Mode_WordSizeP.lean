import Definitions.Def_Foundations_Mode_FactorsP

/-! # Sizes of the public words for CBC and CTR
The message-length set contains at most one entry per permitted block count.
Each entry has unary length bounded by the maximum total message length.
-/
namespace Foundations.ModeWord
open SigabaNeo Cslib Turing

theorem cipher (s k m L : ℕ) : (Cipher.paramsWord (CTR.params s k m L)).length ≤
    2*s+2*k+2*((L+1)*(2*(L*m)+1))+3 := by
  let S := (Finset.range (L+1)).image (·*m)
  have h : ∀ w ∈ (S.sort (·≤·)).map unary,w.length≤L*m := by
    intro w hw;obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hw
    have hn' : n ∈ S := (Finset.mem_sort _).mp hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn'
    simpa [unary] using Nat.mul_le_mul_right m (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hc : S.card ≤ L+1 := (Finset.card_image_le).trans (by simp)
  have hh := Glue.length_encodeTuple_le _ _ h
  have he : (encFinset S).length ≤ (L+1)*(2*(L*m)+1) := hh.trans (by
    simp only [List.length_map,Finset.length_sort];exact Nat.mul_le_mul_right _ hc)
  change (EtMM.pwE (CTR.params s k m L)).length ≤ _
  rw [EtMM.len_pwE];change 2*s+2*k+2*(encFinset S).length+3≤_;omega

/-- Bound both the encoded base parameters and the cipher parameters by one cubic
in the numerical parameters. Setting the base level to zero gives a bound
independent of it for use in the security loss. -/
def total (s t k n m L : ℕ) := s+t+k+n+m+L+1

theorem ctr (s t k n m L : ℕ) :
    (Cipher.paramsWord (CTR.params s k m L)).length+(PRF.paramsWord (CTR.prfParams t k n m)).length+
      k+n+m+L+1 ≤ 64*(total s t k n m L)^3 := by
  have hc := cipher s k m L
  have hp : (PRF.paramsWord (CTR.prfParams t k n m)).length=2*(t+k+n+m)+4 := by
    simp [PRF.paramsWord,CTR.prfParams,GGM.length_encodeTuple',unary];ring
  rw [hp]
  let z := total s t k n m L
  have hs : s≤z := by dsimp [z,total];omega
  have ht : t≤z := by dsimp [z,total];omega
  have hk : k≤z := by dsimp [z,total];omega
  have hn : n≤z := by dsimp [z,total];omega
  have hm : m≤z := by dsimp [z,total];omega
  have hL : L+1≤z := by dsimp [z,total];omega
  have hz : 1≤z := by dsimp [z,total];omega
  have hprod : (L+1)*(2*(L*m)+1) ≤ z*(2*(z*z)+1) := Nat.mul_le_mul hL
    (by have := Nat.mul_le_mul (by omega : L≤z) hm;omega)
  change _≤64*z^3
  nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hz hz) hz, Nat.mul_le_mul_left z (Nat.mul_le_mul hz hz)]

theorem loss (s k n m L : ℕ) : (Cipher.paramsWord (CTR.params s k m L)).length+n+m+L+1 ≤
    64*(s+k+n+m+L+1)^3 := by
  have h := ctr s 0 k n m L
  simp only [total,Nat.add_zero] at h;omega

theorem cbc (s t k n L : ℕ) :
    (Cipher.paramsWord (CBC.params s k n L)).length+(BlockCipher.paramsWord (PRPSwitch.bcParams t k n)).length+
      k+n+L+1 ≤ 64*(s+t+k+n+n+L+1)^3 := by
  have h := ctr s t k n n L
  have hp : (PRF.paramsWord (CTR.prfParams t k n n)).length=2*(t+k+n+n)+4 := by
    simp [PRF.paramsWord,CTR.prfParams,GGM.length_encodeTuple',unary];ring
  have hb : (BlockCipher.paramsWord (PRPSwitch.bcParams t k n)).length=2*(t+k+n)+3 := by
    simp [BlockCipher.paramsWord,PRPSwitch.bcParams,GGM.length_encodeTuple',unary];ring
  rw [hp] at h;rw [hb];unfold CBC.params;dsimp [total] at h;omega

theorem chain (s t k n L : ℕ) :
    (Cipher.paramsWord (CBC.params s k n L)).length+(BlockCipher.paramsWord (PRPSwitch.bcParams t k n)).length+
      k+n+L+1 ≤ 512*(s+t+k+n+L+1)^3 := by
  apply (cbc s t k n L).trans
  have h := Nat.pow_le_pow_left (by omega : s+t+k+n+n+L+1 ≤ 2*(s+t+k+n+L+1)) 3
  rw [mul_pow] at h;omega

theorem chain_loss (s k n L : ℕ) : (Cipher.paramsWord (CBC.params s k n L)).length+n+L+1 ≤
    512*(s+k+n+L+1)^3 := by
  have h := chain s 0 k n L
  simp only [Nat.add_zero] at h;omega

theorem lift {K D C a z : ℕ} (h : a ≤ C*z^3) :
    K*a^D ≤ (K*C^D)*z^(3*D) := by
  rw [pow_mul, Nat.mul_assoc,← mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h D)

end Foundations.ModeWord
