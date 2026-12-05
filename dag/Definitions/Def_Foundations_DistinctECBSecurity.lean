import Definitions.Def_Foundations_DistinctECBChallenger

namespace Foundations.DistinctECBSecurity
open SigabaNeo Cslib DistinctECB.Game DistinctECBChallenger
open NonceChallengeSecurity (erase)

theorem bound (s : ℕ) (p : BlockCipher.Params) (I : Impl BlockCipher.sig) (L : ℕ)
    (hn : 0<p.blockLen) (hc : BlockCipher.Correct p I) (A : Machine 1) :
    ∃ b, let D := machine s p L b A
      D.cost≤factor s p L b*A.cost ∧
      |outputsOne (realExp s p I L false A)-outputsOne (realExp s p I L true A)|≤2*|CBC.bcAdv p I D| := by
  obtain ⟨b,h⟩ := advantage s p I L A
  refine ⟨b,cost ..,?_⟩
  let D := machine s p L b A
  have real := game s p L b A hn (BlockCipher.realPerm p I) (by
    intro g hg
    obtain ⟨k,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    exact ⟨CBCI.eF p I k,(fun x hx => (hc k x (BitString.length_of_mem_support_uniformList hk) hx).1 _
      (by rw [CBCI.enc_eq_eF];simp)), funext (CBCI.enc_eq_eF p I k)⟩)
  have ideal := game s p L b A hn (BlockCipher.idealPerm p) (by
    intro g hg
    obtain ⟨π,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    exact ⟨_,(fun x _ => PRF.funWord_length _),rfl⟩)
  have pr := (congrArg outputsOne real).trans (erase _ (fun _ => ()))
  have pi := (congrArg outputsOne ideal).trans (erase _ (fun _ => ()))
  unfold CBC.bcAdv
  rw [pr,pi]
  exact h

theorem secure (s : ℕ) (p : BlockCipher.Params) (I : Impl BlockCipher.sig) (L : ℕ)
    (hn : 0<p.blockLen) (hc : BlockCipher.Correct p I) (hs : BlockCipher.Secure p I)
    (level : ∀ b,4*2^s*factor s p L b≤2^p.secBits) (A : Machine 1) :
    IndistBits s A.cost (outputsOne (realExp s p I L false A)) (outputsOne (realExp s p I L true A)) := by
  obtain ⟨b,hd,h⟩ := bound s p I L hn hc A
  let D := machine s p L b A
  let F := factor s p L b
  let r := fun b => outputsOne (realExp s p I L b A)
  have sq : (r false-r true)^2≤4*(CBC.bcAdv p I D)^2 := by
    have z := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,mul_pow,sq_abs] at z
    norm_num at z
    exact z
  have pos : 0<F := by
    have := D.one_le_cost
    change D.cost≤F*A.cost at hd
    by_contra! h₀
    have e : F=0 := by omega
    rw [e,Nat.zero_mul] at hd;omega
  have budget : 4*(2:ℝ)^s*(F:ℝ)≤2^p.secBits := by exact_mod_cast level b
  have c : (D.cost:ℝ)≤(F:ℝ)*A.cost := by exact_mod_cast hd
  have sec : (2:ℝ)^p.secBits*(CBC.bcAdv p I D)^2≤D.cost := hs D
  change (2:ℝ)^s*(r false-r true)^2≤A.cost
  apply le_of_mul_le_mul_left _ (by exact_mod_cast pos : 0<(F:ℝ))
  calc
    _ ≤ (F:ℝ)*((2:ℝ)^s*(4*(CBC.bcAdv p I D)^2)) := by gcongr
    _ = (4*(2:ℝ)^s*F)*(CBC.bcAdv p I D)^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right budget (sq_nonneg _)).trans (sec.trans c)

end Foundations.DistinctECBSecurity
