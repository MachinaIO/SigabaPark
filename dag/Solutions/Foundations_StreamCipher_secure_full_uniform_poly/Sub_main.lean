import Definitions.Def_Foundations_StreamCipher_ImplUniform

open SigabaNeo Foundations Foundations.StreamCipher

theorem solution :
    ∃ K D c d : ℕ, ∀ secBits secBits' seedLen outLen : ℕ, ∀ g : Impl PRG.sig,
      PRG.WellFormed (StreamCipher.prgParams secBits' seedLen outLen) g →
      ∃ impl : Impl Cipher.sig,
        StreamCipher.IsStreamImpl (StreamCipher.params secBits seedLen outLen)
          (StreamCipher.prgParams secBits' seedLen outLen) g impl ∧
        Cipher.cost impl ≤ K * (secBits + secBits' + seedLen + outLen + 1)^D * PRG.cost g ∧
        Cipher.Correct (StreamCipher.params secBits seedLen outLen) impl ∧
        (PRG.Secure (StreamCipher.prgParams secBits' seedLen outLen) g →
          2^(secBits+2) * (c * (secBits + secBits' + seedLen + outLen + 1)^d) ≤ 2^secBits' →
          Cipher.SemanticallySecure (StreamCipher.params secBits seedLen outLen) impl) := by
  obtain ⟨K,D,H⟩ := ImplU.streamC_poly.add (MerkleBounds.const 2)
  refine ⟨K,D,2*ReductionUniform.redK,ReductionUniform.redD,fun s t k l g hw => ?_⟩
  have hi : ∃ I, IsStreamImpl (params s k l) (prgParams t k l) g I ∧
      Cipher.cost I ≤ K*(s+t+k+l+1)^D*PRG.cost g := by
    rcases Nat.eq_zero_or_pos l with rfl|hp
    · have hb := H ⟨s,t,k,0⟩
      exact ⟨_,isStreamImpl_zeroImpl s t k g,(cost_zeroImpl_le g).trans (Nat.mul_le_mul_right _
        ((Nat.le_add_left 2 _).trans hb))⟩
    · have hb := H ⟨s,t,k,l⟩
      exact ⟨_,isStreamImpl_streamImpl s t k l g hw hp,(cost_streamImpl_le s t k l g).trans
        (Nat.mul_le_mul_right _ ((Nat.le_add_right _ 2).trans hb))⟩
  obtain ⟨I,hI,hcost⟩ := hi
  have hm : ∀ m, Cipher.IsMsg (params s k l) m → m.length ≤ (prgParams t k l).outLen :=
    fun _ h => isMsg_params.mp h
  refine ⟨I,hI,hcost,correct_of_isStreamImpl _ _ _ _ hI hw rfl hm ?_,fun hG hbits => ?_⟩
  · intro key
    obtain ⟨w,hw⟩ := ElGamalM.run_pure_of_det _ (g.deterministic PRG.Alg.gen rfl)
      (encodeTuple [PRG.paramsWord (prgParams t k l),key])
    rw [gen_eq_map,hw,PMF.pure_map]; exact ⟨_,rfl⟩
  · apply semanticallySecure_of_kits _ _ _ _ hI hw hG rfl hm (handlerKit s t k l) ReductionPost.postKit
    apply le_trans (Nat.mul_le_mul_left _ _) hbits
    have h0 := ReductionUniform.redFactor_handlerKit_le s t k l false
    have h1 := ReductionUniform.redFactor_handlerKit_le s t k l true
    rw [Nat.mul_assoc]; omega
