import Definitions.Def_Foundations_FeistelThreeTape

open Foundations Foundations.FeistelThreeTape SigabaNeo Cslib

theorem solution (u s k n : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (FeistelThreeGame.params s k n) I) :
    BlockCipher.Correct (FeistelThreeGame.bcParams u k n) (impl u s k n I) ∧
    BlockCipher.cost (impl u s k n I) ≤ 2*budget u s k n (I.machine PRF.Alg.eval).cost ∧
    ∀ (a b c : BitString k) (l r : BitString n) (rev : Bool),
      let pp := BlockCipher.paramsWord (FeistelThreeGame.bcParams u k n)
      let f := FeistelThreeGame.round s k n I
      let perm := Crypto.LubyRackoff.feistel3 (f a) (f b) (f c)
      (mode u s k n I rev).run (encodeTuple [pp,PRF.funWord a ++ PRF.funWord b ++ PRF.funWord c,pairWord (l,r)]) =
        PMF.pure (encodeTuple [pairWord (if rev then perm.symm (l,r) else perm (l,r))]) := by
  exact ⟨correct u s k n I hf,cost u s k n I,run u s k n I hf⟩
