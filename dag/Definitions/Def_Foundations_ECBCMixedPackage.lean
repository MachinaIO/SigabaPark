import Definitions.Def_Foundations_ECBCMixedWire

/-! Strong-forgery experiment for the mixed-length packaged ECBC signer. -/
namespace Foundations.ECBCMixedPackage
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion HashComposeMachineView
open PRFMAC

def raw {T w : ℕ} (f : Relay.WordLe T → Block w) (x : W) : W :=
  if h : x.length≤T then PRF.funWord (f ⟨x,h⟩) else []

theorem game (bits L w : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (G E : Machine)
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
  dsimp only
  let pm : MAC.Params := ⟨bits,2*c.keyLen,Finset.range (c.blockLen*L+1)⟩
  rw [forgeExp_eq_forgeWith,ECBCMixedDomain.table]
  change ((uniformWord (2*c.keyLen)).bind _) = _
  rw [show uniformWord (2*c.keyLen)=_ from (two_mul c.keyLen).symm ▸ BitString.uniformList_add c.keyLen c.keyLen]
  simp only [PMF.bind_bind,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  apply Probability.PMF.bind_congr_on_support
  intro j hj
  have lk := BitString.length_of_mem_support_uniformList hk
  have lj := BitString.length_of_mem_support_uniformList hj
  have both : (k++j).length=pm.keyLen := by simp [pm,lk,lj,two_mul]
  let I := BlockMACPackage.impl pm (Cipher.paramsWord p) _ (ECBCCallerPackage.det p c L w G E hd ed)
  let H := TruncatedCBC.first hw ∘ g j ∘ CBCFreshCollision.tag (f k) ∘ ECBCMixedWire.embed (L:=L) hn
  have laws (x : W) (hx : MAC.IsMsg pm x) : MAC.sign pm I (k++j) x=PMF.pure (raw H x) ∧
      ∀ t, MAC.accepts pm I (k++j) x t=PMF.pure (decide (raw H x=t)) := by
    have cap : x.length≤c.blockLen*L := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
    have law := ECBCCallerMachine.law p c L w (k++j) x G E both hn cap (CBCFixedInputs.raw (f k)) (CBCFixedInputs.raw (g j))
      (fun u hu => by rw [List.take_left' lk];exact ⟨inner k u lk hu,PRF.funWord_length _⟩)
      (fun u hu => by rw [List.drop_left' lk];exact ⟨outer j u lj hu,PRF.funWord_length _⟩)
    have hs := BlockMACPackage.laws pm (Cipher.paramsWord p) _ (ECBCCallerPackage.det p c L w G E hd ed) (k++j) x both hx
    rw [law] at hs
    simp only [PMF.pure_map,dec1_encodeTuple_single] at hs
    have out := ECBCMixedWire.word hn w hw (f k) (g j) (⟨x,cap⟩ : Relay.WordLe (c.blockLen*L))
    simpa only [I,H,raw,dif_pos cap,Function.comp_apply,←out] using hs
  apply forgeWith_congr
  · exact fun x hx => (laws x hx).1
  · intro x t hx
    change MAC.accepts pm I (k++j) x t = accLaw (fun y => PMF.pure (raw H y)) x t
    rw [accLaw,PMF.pure_map]
    exact (laws x hx).2 t
end Foundations.ECBCMixedPackage
