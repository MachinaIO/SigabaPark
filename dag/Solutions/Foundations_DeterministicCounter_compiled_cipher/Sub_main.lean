import Definitions.Def_Foundations_DeterministicCounterMachine

open Foundations SigabaNeo Foundations.DeterministicCounter

theorem solution (u s : ℕ) (p : PRF.Params) (I : Impl PRF.sig)
    (t : ℕ) (ht : t ≤ 2^p.inLen) (hf : PRF.WellFormed p I) :
    let q := StreamCipher.params u p.keyLen (t*p.outLen)
    let c := cipher u s p I t ht
    Cipher.cost c ≤ (StreamCipher.streamC u s p.keyLen (t*p.outLen)+2)*
      PRFOutputBlocks.Generator.costBound s p I t ∧ Cipher.Correct q c ∧
    (∀ m : List Bool, m.length ≤ t*p.outLen →
      (uniformWord p.keyLen).bind (fun k => Cipher.enc q c k m) = oneTime p t ht m (PRF.realFun p I) ∧
      oneTime p t ht m (PRF.idealFun p) = uniformWord m.length) := by
  exact ⟨cost ..,correct _ _ _ _ _ _ hf,fun m hm =>
    ⟨real_ciphertext _ _ _ _ _ _ hf m hm,ideal_oneTime _ _ _ m hm⟩⟩
