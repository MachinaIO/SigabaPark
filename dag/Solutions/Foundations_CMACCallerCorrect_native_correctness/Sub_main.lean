import Definitions.Def_Foundations_CMACCallerCorrect

open Foundations
open SigabaNeo SigabaNeo.Tape Cslib Turing PRFMAC PRFMAC.TapeRed
open PrefixCBCExpansion (Block)
open CMACCallerMachine (machine)
open Foundations.CMACCallerCorrect

theorem solution (bits T : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (r : W) (G : Machine) (w : ℕ)
    (hd : G.Deterministic) (hn : 0<c.blockLen) (g : W → W → W)
    (block : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (g k x)) ∧ (g k x).length=c.blockLen) :
    MAC.Correct ⟨bits,c.keyLen,Finset.range (T+1)⟩ (system bits T p c r G w hd) := by
  exact Foundations.CMACCallerCorrect.correct bits T p c r G w hd hn g block
