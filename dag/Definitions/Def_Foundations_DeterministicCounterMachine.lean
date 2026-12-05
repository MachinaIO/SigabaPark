import Definitions.Def_Foundations_DeterministicCounter
import Definitions.Def_Foundations_PRFOutputBlocksGenerator
import Definitions.Def_Foundations_StreamCipher_ImplUniform

/-! # Compiled deterministic counter mode, Boneh–Shoup §4.4.4.1
The generator evaluates the PRF at successive binary counters. Both cipher
operations XOR the message with the matching prefix of that generator. -/
namespace Foundations.DeterministicCounter
open SigabaNeo Cslib PRFOutputBlocks

noncomputable def generator (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ)
    (ht : t ≤ 2^p.inLen) := Generator.impl s p I t (counters p.inLen t ht)

noncomputable def cipher (u s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ)
    (ht : t ≤ 2^p.inLen) :=
  let g := generator s p I t ht
  if t*p.outLen = 0 then StreamCipher.zeroImpl g
  else StreamCipher.streamImpl u s p.keyLen (t*p.outLen) g

theorem stream_law (u s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ)
    (ht : t ≤ 2^p.inLen) (hf : PRF.WellFormed p I) :
    StreamCipher.IsStreamImpl (StreamCipher.params u p.keyLen (t*p.outLen)) (params s p t)
      (generator s p I t ht) (cipher u s p I t ht) := by
  let g := generator s p I t ht
  change StreamCipher.IsStreamImpl _ (StreamCipher.prgParams s p.keyLen (t*p.outLen)) g _
  unfold cipher
  split
  next h =>
    rw [h]
    exact StreamCipher.isStreamImpl_zeroImpl u s p.keyLen g 
  next h =>
    exact StreamCipher.isStreamImpl_streamImpl _ _ _ _ g
      (Generator.wellFormed s p I t _ hf) (Nat.pos_of_ne_zero h)

theorem correct (u s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ)
    (ht : t ≤ 2^p.inLen) (hf : PRF.WellFormed p I) :
    Cipher.Correct (StreamCipher.params u p.keyLen (t*p.outLen)) (cipher u s p I t ht) := by
  let g := generator s p I t ht
  apply StreamCipher.correct_of_isStreamImpl _ _ g _ (stream_law u s p I t ht hf)
    (Generator.wellFormed s p I t _ hf) rfl (fun _ h => StreamCipher.isMsg_params.mp h)
  intro k
  obtain ⟨w,hw⟩ := ElGamalM.run_pure_of_det _ (g.deterministic PRG.Alg.gen rfl)
    (encodeTuple [PRG.paramsWord (params s p t),k])
  rw [StreamCipher.gen_eq_map,hw,PMF.pure_map]
  exact ⟨_,rfl⟩

theorem real_ciphertext (u s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ)
    (ht : t ≤ 2^p.inLen) (hf : PRF.WellFormed p I) (m : List Bool) (hm : m.length ≤ t*p.outLen) :
    (uniformWord p.keyLen).bind (fun k => Cipher.enc (StreamCipher.params u p.keyLen (t*p.outLen))
      (cipher u s p I t ht) k m) = oneTime p t ht m (PRF.realFun p I) := by
  simp only [oneTime,PRF.realFun,PMF.bind_map,PMF.map_bind,Function.comp_apply]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have h := BitString.length_of_mem_support_uniformList hk
  rw [((stream_law u s p I t ht hf) k h).1 m (StreamCipher.isMsg_params.mpr hm)]
  unfold generator
  rw [Generator.run_generator _ _ _ _ _ _ h]

theorem cost (u s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ) (ht : t ≤ 2^p.inLen) :
    Cipher.cost (cipher u s p I t ht) ≤
      (StreamCipher.streamC u s p.keyLen (t*p.outLen)+2)*Generator.costBound s p I t := by
  let g := generator s p I t ht
  have hg : PRG.cost g ≤ Generator.costBound s p I t := Generator.machine_cost .. 
  unfold cipher
  split
  · exact (StreamCipher.cost_zeroImpl_le _).trans (Nat.mul_le_mul (Nat.le_add_left ..) hg)
  · exact (StreamCipher.cost_streamImpl_le ..).trans (Nat.mul_le_mul (Nat.le_add_right ..) hg)

theorem secure_of_generator (u s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ)
    (ht : t ≤ 2^p.inLen) (hf : PRF.WellFormed p I)
    (hg : PRG.Secure (params s p t) (generator s p I t ht))
    (hb : 2^(u+2)*(2*StreamCipher.ReductionUniform.redK*
      (u+s+p.keyLen+t*p.outLen+1)^StreamCipher.ReductionUniform.redD) ≤ 2^s) :
    Cipher.SemanticallySecure (StreamCipher.params u p.keyLen (t*p.outLen)) (cipher u s p I t ht) := by
  let l := t*p.outLen
  apply StreamCipher.semanticallySecure_of_kits _ _ _ _ (stream_law u s p I t ht hf)
    (Generator.wellFormed s p I t _ hf) hg rfl (fun _ h => StreamCipher.isMsg_params.mp h)
    (StreamCipher.handlerKit u s p.keyLen l) StreamCipher.ReductionPost.postKit
  apply le_trans (Nat.mul_le_mul_left _ _) hb
  have h₀ := StreamCipher.ReductionUniform.redFactor_handlerKit_le u s p.keyLen l false
  have h₁ := StreamCipher.ReductionUniform.redFactor_handlerKit_le u s p.keyLen l true
  rw [Nat.mul_assoc]
  change _ ≤ 2 * (StreamCipher.ReductionUniform.redK * (u+s+p.keyLen+l+1)^StreamCipher.ReductionUniform.redD)
  rw [two_mul]
  exact Nat.add_le_add h₀ h₁

end Foundations.DeterministicCounter
