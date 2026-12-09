import Definitions.Def_Foundations_CMACTruncatedGame
import Definitions.Def_Foundations_ECBCMixedForgery

/-! # Packaged forgery experiment for mixed-length single-key CMAC
Boneh–Shoup §§6.7 and 6.10. The key has exactly the primitive key length.
Every input of length zero through T is legal and the checker accepts only a
fresh valid message-tag pair. -/
namespace Foundations.CMACMixedPackage
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion HashComposeMachineView PRFMAC
open ECBCMixedPackage (raw)
def params (bits κ T : ℕ) : MAC.Params := ⟨bits,κ,Finset.range (T+1)⟩
theorem game (bits T w : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (r : W)
    (G : Machine) (hd : G.Deterministic) (hn : 0<c.blockLen) (hw : w≤c.blockLen)
    (g : W → Block c.blockLen → Block c.blockLen)
    (block : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (CBCFixedInputs.raw (g k) x)))
    (A : Machine 1) :
    let pm := params bits c.keyLen T
    let I := CMACCallerCorrect.system bits T p c r G w hd
    MAC.forgeExp pm I A=((uniformWord c.keyLen).map g).bind fun f =>
      gameWith pm (fun m => PMF.pure (raw (CMACTruncatedGame.tag (T:=T) hn r w f) m)) A := by
  dsimp only
  let pm := params bits c.keyLen T
  let I := CMACCallerCorrect.system bits T p c r G w hd
  rw [forgeExp_eq_forgeWith,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have lk := BitString.length_of_mem_support_uniformList hk
  let H := CMACTruncatedGame.tag (T:=T) hn r w (g k)
  have laws (x : W) (hx : MAC.IsMsg pm x) : MAC.sign pm I k x=PMF.pure (raw H x) ∧
      ∀ t, MAC.accepts pm I k x t=PMF.pure (decide (raw H x=t)) := by
    have cap : x.length≤T := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
    have hs := BlockMACPackage.laws pm (Cipher.paramsWord p) _ (CMACCallerMachine.det p c r G T w hd) k x lk hx
    have law := CMACCallerMachine.law p c r k G T w lk hn (CBCFixedInputs.raw (g k))
      (fun u hu => ⟨block k u lk hu,PRF.funWord_length _⟩) x cap
    rw [law] at hs
    simp only [PMF.pure_map,dec1_encodeTuple_single] at hs
    have len := CMACCallerCorrect.size c.blockLen hn r (CBCFixedInputs.raw (g k))
      (fun _ _ => PRF.funWord_length _) x w
    rw [Nat.min_eq_left hw] at len
    have out : raw H x = CMACCallerCorrect.tag c.blockLen hn r (CBCFixedInputs.raw (g k)) x w := by
      simp only [raw,dif_pos cap,H,CMACTruncatedGame.tag]
      generalize CMACCallerCorrect.tag c.blockLen hn r (CBCFixedInputs.raw (g k)) x w = v at len ⊢
      rw [←len,PRF.funWord_wordFun]
    rw [out]
    exact hs
  apply forgeWith_congr
  · exact fun x hx => (laws x hx).1
  · intro x t hx
    change MAC.accepts pm I k x t = accLaw (fun y => PMF.pure (raw H y)) x t
    rw [accLaw,PMF.pure_map]
    exact (laws x hx).2 t

end Foundations.CMACMixedPackage
