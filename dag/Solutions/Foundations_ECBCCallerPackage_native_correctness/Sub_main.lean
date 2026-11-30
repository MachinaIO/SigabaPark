import Definitions.Def_Foundations_ECBCCallerPackage

open Foundations
open SigabaNeo SigabaNeo.Tape Cslib Turing GlueP ElGamalM GGMHM
open ECBCCallerMachine (machine tag)
open PRFMAC PRFMAC.TapeRed
open Foundations.ECBCCallerPackage

theorem solution (bits L w : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (G E : Machine)
    (hd : G.Deterministic) (ed : E.Deterministic) (hn : 0<c.blockLen) (f g : W → W → W)
    (inner : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (f k x)) ∧ (f k x).length=c.blockLen)
    (outer : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      E.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (g k x)) ∧ (g k x).length=c.blockLen) :
    let pm : MAC.Params := ⟨bits,2*c.keyLen,Finset.range (c.blockLen*L+1)⟩
    MAC.Correct pm (BlockMACPackage.impl pm (Cipher.paramsWord p) (machine p c L w G E) (det p c L w G E hd ed)) := by
  exact Foundations.ECBCCallerPackage.correct bits L w p c G E hd ed hn f g inner outer
