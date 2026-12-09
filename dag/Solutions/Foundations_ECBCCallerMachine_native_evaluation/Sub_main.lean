import Definitions.Def_Foundations_ECBCCallerMachine

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM
open ECBCCallerStages (W splitP inner outer)
open Foundations.ECBCCallerMachine

theorem solution (p : Cipher.Params) (c : BlockCipher.Params) (L w : ℕ) (k q : W) (G E : Machine)
    (hk : k.length=2*c.keyLen) (hn : 0<c.blockLen) (hq : q.length ≤ c.blockLen*L) (f g : W → W)
    (hf : ∀ x : W,x.length=c.blockLen → G.run (encodeTuple [CBCI.pwB c,k.take c.keyLen,x])=
      PMF.pure (MultiTapeTM.frame (f x)) ∧ (f x).length=c.blockLen)
    (hg : ∀ x : W,x.length=c.blockLen → E.run (encodeTuple [CBCI.pwB c,k.drop c.keyLen,x])=
      PMF.pure (MultiTapeTM.frame (g x)) ∧ (g x).length=c.blockLen) :
    (machine p c L w G E).run (encodeTuple [Cipher.paramsWord p,k,q])=PMF.pure (encodeTuple [tag c.blockLen hn w f g q]) := by
  exact Foundations.ECBCCallerMachine.law p c L w k q G E hk hn hq f g hf hg
