import Definitions.Def_Foundations_Impl_PRPSwitch

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen blockLen : ℕ) :
    ∀ impl : Impl BlockCipher.sig,
      BlockCipher.Correct (PRPSwitch.bcParams secBits' keyLen blockLen) impl →
      ∃ f : Impl PRF.sig,
        (∀ k x : List Bool, k.length = keyLen → x.length = blockLen →
          PRF.eval (PRPSwitch.prfParams secBits keyLen blockLen) f k x =
            BlockCipher.enc (PRPSwitch.bcParams secBits' keyLen blockLen) impl k x) ∧
        PRF.cost f ≤ PRPSwitch.prfC secBits' secBits keyLen blockLen * BlockCipher.cost impl ∧
        PRF.WellFormed (PRPSwitch.prfParams secBits keyLen blockLen) f ∧
        (BlockCipher.Secure (PRPSwitch.bcParams secBits' keyLen blockLen) impl →
          2 ^ (secBits + 2) * PRPSwitch.redC secBits keyLen blockLen ≤ 2 ^ secBits' →
          2 * secBits + 3 ≤ blockLen →
          PRF.Secure (PRPSwitch.prfParams secBits keyLen blockLen) f) :=
  fun impl hC => ⟨_, PRPSwitch.blockCipher_prf secBits secBits' keyLen blockLen impl hC⟩
