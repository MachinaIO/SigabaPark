import Definitions.Def_Foundations_DistinctECBMachine

open Foundations SigabaNeo Cslib Foundations.DistinctECB Foundations.PRFOutputBlocks

theorem solution {ι : Type} (s : ℕ) (p : BlockCipher.Params)
    (E : Impl BlockCipher.sig) (hc : BlockCipher.Correct p E) (hs : BlockCipher.Secure p E)
    (μ : PMF ι) (t : ι → ℕ) (es : (i : ι) → Bool → Fin (t i) ↪ BitString p.blockLen)
    (A : ι → Machine) (C : ℕ) (hC : ∀ i b,
      Reduction.factor 0 (PRPSwitch.prfParams 0 p.keyLen p.blockLen) (t i) (es i b)*(A i).cost ≤ C) :
    let law := fun b => μ.bind fun i =>
      (((Cipher.cipherLaw (Runtime.params s p (t i)) (Runtime.impl s p (t i) E)
        (points (es i b)).flatten).map (frame p (t i))).bind (A i).run)
    |((law false) [true]).toReal - ((law true) [true]).toReal| ≤
      2*Real.sqrt ((C : ℝ)/2^p.secBits) := by
  apply PRPSwitch.abs_bind_sub_le _ _ _ _ _ (by positivity)
  intro i
  obtain ⟨b,hg,hcost⟩ := fixed_pair p E hc (t i) (es i) (A i)
  let B := wrapper p (t i) (es i b) (A i)
  have hh := hs B
  unfold IndistBits at hh
  have hh' : (B.cost : ℝ) ≤ C := by exact_mod_cast hcost.trans (hC i b)
  have hsquare : (outputsOne (BlockCipher.bcExp p (BlockCipher.realPerm p E) B) -
      outputsOne (BlockCipher.bcExp p (BlockCipher.idealPerm p) B))^2 ≤ (C:ℝ)/2^p.secBits := by
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm]
    exact hh.trans hh'
  have h := Real.sqrt_le_sqrt hsquare
  rw [Real.sqrt_sq_eq_abs] at h
  simp only [Runtime.cipher_law]
  exact hg.trans (mul_le_mul_of_nonneg_left h (by norm_num))
