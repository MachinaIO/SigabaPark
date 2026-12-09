import Definitions.Def_Foundations_Impl_OTP
import CslibFrontier.Probability.PMF.Bind

open SigabaNeo Foundations

theorem solution (R : Registry) (secBits L : ℕ) :
    Spec (ShannonCipher (OTP.params secBits L)) R (OTP.shannonSubmission R secBits L) := by
  have hmsg : ∀ m, Cipher.IsMsg (OTP.params secBits L) m → m.length = L := by
    intro m hm
    simpa [Cipher.IsMsg, HasLen, OTP.params] using hm
  -- For a uniform key, `E(k, m) = k ⊕ m` is uniform for every message of length `L`.
  have key : ∀ m : List Bool, m.length = L →
      Cipher.cipherLaw (OTP.params secBits L) (OTP.impl secBits L) m = uniformWord L := by
    intro m hm
    unfold Cipher.cipherLaw
    calc (uniformWord L).bind (fun k => Cipher.enc (OTP.params secBits L) (OTP.impl secBits L) k m)
        = (uniformWord L).bind (fun k => PMF.pure (OTP.xorWord k m)) := by
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
          exact OTP.enc_eq secBits L k m
            (Cslib.BitString.length_of_mem_support_uniformList hk).le hm.le
      _ = (uniformWord L).map (fun k => OTP.xorWord k m) := PMF.bind_pure_comp _ _
      _ = uniformWord L :=
          Cslib.BitString.uniformList_map_of_bijective _ (OTP.xorWord_right_bijective m)
            (fun k => OTP.length_xorWord k m) L
  refine ⟨fun (i : Fin 2) _ => ?_, ?_⟩
  · show (if i = 0 then Cipher.Correct (OTP.params secBits L) (OTP.impl secBits L)
      else Cipher.PerfectlySecure (OTP.params secBits L) (OTP.impl secBits L))
    split_ifs
    · -- correctness: `D(k, E(k, m)) = k ⊕ (k ⊕ m) = m`
      intro k m hk hm
      have hk' : k.length = L := hk
      have hm' := hmsg m hm
      unfold Cipher.decryptLaw
      rw [OTP.enc_eq secBits L k m hk'.le hm'.le, PMF.pure_bind,
        OTP.dec_eq secBits L k _ hk'.le (by rw [OTP.length_xorWord]; omega),
        OTP.xorWord_cancel k m (by omega)]
      exact PMF.pure_apply_self m
    · -- perfect security: the ciphertext of every message is uniform
      intro m₀ m₁ h₀ h₁
      rw [key m₀ (hmsg m₀ h₀), key m₁ (hmsg m₁ h₁)]
  · show Cipher.cost (OTP.impl secBits L) ≤ OTP.N secBits L
    rw [OTP.cost_impl]
