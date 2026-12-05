import Definitions.Def_Foundations_ECBCCallerMachine

/-! # Packaged two-key ECBC signing, verification and a fixed-message-length forgery bound -/
namespace Foundations.ECBCCallerPackage
open SigabaNeo SigabaNeo.Tape Cslib Turing GlueP ElGamalM GGMHM
open ECBCCallerMachine (machine tag)
open PRFMAC PRFMAC.TapeRed
abbrev W := List Bool

theorem det (p : Cipher.Params) (c : BlockCipher.Params) (L w : ℕ) (G E : Machine)
    (hd : G.Deterministic) (ed : E.Deterministic) : (machine p c L w G E).Deterministic := by
  apply Carry.deterministic_andThenLin
  · apply Carry.deterministic_carry
    · apply Carry.deterministic_carry
      · exact LamportEntryU.det_parse _ _ _ _ (ECBCCallerStages.flags_split ..).2
      · unfold EncodedPRFPadTape.machine
        apply deterministic_boundedM
        exact SchnorrM.SchnorrImpl.cf_seq rfl (EncodedPRFPadTape.shape ..).2
      · exact LamportEntryU.det_parse _ _ _ _ (ECBCCallerStages.flags_inner ..).2
    · exact Carry.deterministic_andThenLin _ _ (CBCFixedForgery.det p c (L+1) G hd)
        (deterministic_boundedM _ (cf_dec1P ..) _)
    · exact LamportEntryU.det_parse _ _ _ _ (ECBCCallerStages.flags_outer ..).2
  · exact Carry.deterministic_andThenLin _ _ ed (LamportEntryU.det_parse _ _ _ _ (BlockTagStages.cut_flags ..).2)

theorem correct (bits L w : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (G E : Machine)
    (hd : G.Deterministic) (ed : E.Deterministic) (hn : 0<c.blockLen) (f g : W → W → W)
    (inner : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (f k x)) ∧ (f k x).length=c.blockLen)
    (outer : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      E.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (g k x)) ∧ (g k x).length=c.blockLen) :
    let pm : MAC.Params := ⟨bits,2*c.keyLen,Finset.range (c.blockLen*L+1)⟩
    MAC.Correct pm (BlockMACPackage.impl pm (Cipher.paramsWord p) (machine p c L w G E) (det p c L w G E hd ed)) := by
  apply BlockMACPackageCorrect.correct _ _ (machine p c L w G E) (det p c L w G E hd ed)
    (fun k q => tag c.blockLen hn w (f (k.take c.keyLen)) (g (k.drop c.keyLen)) q)
  intro k q hk hq
  change k.length=2*c.keyLen at hk
  apply ECBCCallerMachine.law p c L w k q G E hk hn (Nat.le_of_lt_succ (Finset.mem_range.mp hq))
  · exact fun x hx => inner _ x (by simp [hk] <;> omega) hx
  · exact fun x hx => outer _ x (by simp [hk] <;> omega) hx

theorem forgery (bits L m w : ℕ) (p : Cipher.Params) (c : BlockCipher.Params) (G E : Machine)
    (hd : G.Deterministic) (ed : E.Deterministic) (hn : 0<c.blockLen) (hm : m≤c.blockLen*L) (f g : W → W → W)
    (inner : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      G.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (f k x)) ∧ (f k x).length=c.blockLen)
    (outer : ∀ k x : W,k.length=c.keyLen → x.length=c.blockLen →
      E.run (encodeTuple [CBCI.pwB c,k,x])=PMF.pure (MultiTapeTM.frame (g k x)) ∧ (g k x).length=c.blockLen)
    (A : Machine 1) :
    let κ := 2*c.keyLen
    let v := min w c.blockLen
    let pm := params bits κ m
    let pf := prfParams bits κ m v
    let I := BlockMACPackage.impl pm (Cipher.paramsWord p) (machine p c L w G E) (det p c L w G E hd ed)
    let B := machB bits κ m v A
    let H := BlockMACForgery.family κ (fun k => tag c.blockLen hn w (f (k.take c.keyLen)) (g (k.drop c.keyLen)))
    MAC.Correct pm I ∧ B.cost ≤ redFactor bits κ m v*A.cost ∧ prob (MAC.forgeExp pm I A) (·=true) ≤
      |outputsOne (PRF.prfExp pf H B)-outputsOne (PRF.prfExp pf (PRF.idealFun pf) B)|+(1/2)^v := by
  apply BlockMACForgery.bound bits (2*c.keyLen) m (min w c.blockLen) (Cipher.paramsWord p)
    (machine p c L w G E) (det p c L w G E hd ed)
    (fun k => tag c.blockLen hn w (f (k.take c.keyLen)) (g (k.drop c.keyLen))) _ A
  intro k q hk hq
  have a := inner (k.take c.keyLen)
  have ha : (k.take c.keyLen).length=c.keyLen := by simp [hk] <;> omega
  have hb : (k.drop c.keyLen).length=c.keyLen := by simp [hk] <;> omega
  refine ⟨ECBCCallerMachine.law p c L w k q G E hk hn (hq.le.trans hm) _ _ (fun x hx => a x ha hx)
    (fun x hx => outer _ x hb hx),?_⟩
  unfold tag
  rw [List.length_take,(outer _ _ hb _).2]
  apply BlockTagStages.digest_width _ _ (fun x hx => (a x ha hx).2) _ (by simp)
  intro z hz
  exact (ANSIRawMachine.chunks c.blockLen hn _ ⟨_,EncodedPRF.pad_len hn q⟩).2.1 z hz
end Foundations.ECBCCallerPackage
