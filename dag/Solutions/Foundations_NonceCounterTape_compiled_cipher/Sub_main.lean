import Definitions.Def_Foundations_NonceCounterTape

open Foundations Foundations.NonceCounterTape SigabaNeo Cslib

theorem solution : ∃ K D : ℕ, ∀ (p : Cipher.Params) (q : PRF.Params) (v d : ℕ) (f : Impl PRF.sig),
    PRF.WellFormed q f → p.keyLen=q.keyLen → d+v=q.inLen →
    (∀ m, Cipher.IsMsg p m → CTR.blocks q.outLen m ≤ 2^d) →
    (∀ m, Cipher.IsMsg p m → CTR.blocks q.outLen m*q.outLen=m.length) →
    let M := impl p q v d f
    NonceCipher.Correct (NonceCounterWire.params p v) M ∧
    NonceCipher.cost M ≤ 1000000*NonceCounterWire.budget p v d*(K*(CTRPad.publicSize ⟨p,q,2^d⟩+1)^D*(PRF.cost f)^6) ∧
    ∀ k m x, k.length=p.keyLen → Cipher.IsMsg p m → x.length=v →
      NonceCipher.enc (NonceCounterWire.params p v) M k m x =
        CTR.decLaw q.inLen q.outLen (PRF.eval q f k) (NonceCounterWire.iv d x) m := by
  obtain ⟨K,D,h⟩ := cost
  exact ⟨K,D,fun p q v d f hf hk hi hb hw =>
    ⟨correct p q v d f hf hk hi hb hw,h p q v d f,law p q v d f hf hk hi hb hw⟩⟩
