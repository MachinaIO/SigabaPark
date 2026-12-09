import Definitions.Def_Foundations_NonceStrideCipher

open Foundations SigabaNeo Cslib Foundations.NonceStrideCipher Foundations.NonceCounterWire

theorem solution : ∃ K D : ℕ, ∀ (p : Cipher.Params) (q : PRF.Params) (v L : ℕ) (f : Impl PRF.sig),
    NonceCipher.cost (NonceStrideCipher.impl p q v L f) ≤ 1000000*NonceStrideWire.budget p v q.inLen L*
      (K*(CTRPad.publicSize ⟨p,q,L⟩+1)^D*(PRF.cost f)^6) ∧
    (PRF.WellFormed q f → p.keyLen=q.keyLen → 2^v*L ≤ 2^q.inLen →
      NonceCipher.Correct (params p v) (NonceStrideCipher.impl p q v L f)) := by
  obtain ⟨K,D,h⟩ := NonceStrideCipher.cost
  exact ⟨K,D,fun p q v L f => ⟨h ..,NonceStrideCipher.correct p q v L f⟩⟩
