import Definitions.Def_Foundations_CMACStandardMachine

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM BlockTagStages CMACDoubling PrefixCBCExpansion
open Foundations.CMACStandardMachine

theorem solution (p : Cipher.Params) (c : BlockCipher.Params) (r k : W) (G : Machine) (T w : ℕ)
    (hk : k.length=c.keyLen) (hn : 0<c.blockLen) (f : W → W)
    (hf : ∀ x : W,x.length=c.blockLen → G.run (encodeTuple [CBCI.pwB c,k,x]) =
      PMF.pure (MultiTapeTM.frame (f x)) ∧ (f x).length=c.blockLen) (q : W) (hq : q.length ≤ T) :
    let s := f (zero c.blockLen)
    (machine p c r k G T w).run q = PMF.pure (encodeTuple [
      (CBCTagTape.digest f (zero c.blockLen) (blocks c.blockLen hn r s q)).take w]) := by
  exact Foundations.CMACStandardMachine.law p c r k G T w hk hn f hf q hq
