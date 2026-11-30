import Definitions.Def_Foundations_ECBCMixedPackage

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion HashComposeMachineView
open PRFMAC
open Foundations.ECBCMixedPackage

theorem solution (bits L w : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (G E : Machine)
    (hd : G.Deterministic) (ed : E.Deterministic) (hn : 0<c.blockLen) (hw : w≤c.blockLen)
    (f g : W → Block c.blockLen → Block c.blockLen)
    (inner : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (CBCFixedInputs.raw (f k) x)))
    (outer : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      E.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (CBCFixedInputs.raw (g k) x)))
    (A : Machine 1) :
    let pm : MAC.Params := ⟨bits,2*c.keyLen,Finset.range (c.blockLen*L+1)⟩
    let I := BlockMACPackage.impl pm (Cipher.paramsWord p) (ECBCCallerMachine.machine p c L w G E)
      (ECBCCallerPackage.det p c L w G E hd ed)
    let D := ECBCMixedDomain.table hw (ECBCMixedWire.embed (L:=L) hn)
      ((uniformWord c.keyLen).map f) ((uniformWord c.keyLen).map g)
    MAC.forgeExp pm I A=D.bind fun h => gameWith pm (fun x => PMF.pure (raw h x)) A := by
  exact Foundations.ECBCMixedPackage.game bits L w p c G E hd ed hn hw f g inner outer A
