import Definitions.Def_Foundations_ANSIRawMachine

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM BlockTagStages CMACDoubling
open Foundations.ANSIRawMachine

theorem solution (p : Cipher.Params) (c : BlockCipher.Params) (k j : W) (G E : Machine) (L w : ℕ)
    (hk : k.length=c.keyLen) (hn : 0<c.blockLen) (f g : W → W)
    (hf : ∀ x : W,x.length=c.blockLen → G.run (encodeTuple [CBCI.pwB c,k,x])=
      PMF.pure (MultiTapeTM.frame (f x)) ∧ (f x).length=c.blockLen)
    (hg : ∀ x : W,x.length=c.blockLen → E.run (encodeTuple [CBCI.pwB c,j,x])=
      PMF.pure (MultiTapeTM.frame (g x)) ∧ (g x).length=c.blockLen)
    (q : W) (hq : q.length ≤ c.blockLen*L) :
    let b := chunk c.blockLen hn (EncodedPRF.pad c.blockLen q)
    (machine p c k j G E L w).run q = PMF.pure (encodeTuple [
      (g (CBCTagTape.digest f (List.replicate c.blockLen false) b)).take w]) := by
  exact Foundations.ANSIRawMachine.law p c k j G E L w hk hn f g hf hg q hq
