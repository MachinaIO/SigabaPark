import Definitions.Def_Foundations_CramerShoup_KeyPower

/-!
# Packing the Cramer–Shoup key pair

The final key-generation stage frames the public hash key twice, copies the six
secret exponent frames to the secret key and the four group frames to the
public key, then emits the two outer frames.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.DHM Foundations.SchnorrM SchnorrImpl

variable (C : CramerShoup.Comp)

def expFrameLen := 2 * W C + 1
def groupFrameLen := 2 * C.P.width + 1
def hashFrameLen := 2 * C.pH.keyLen + 1

def packPost : Prog 42 :=
  .prim (.copy 10 0) ⨾ outG 7 10 C.pH.keyLen ⨾ .prim (.copy 8 7) ⨾
    NumberKit.dropN 10 (expFrameLen C) ⨾
    NumberKit.moveN 8 10 (6*expFrameLen C) ⨾ NumberKit.moveN 7 10 (4*groupFrameLen C) ⨾
    outG 1 7 (hashFrameLen C + 4*groupFrameLen C) ⨾
    outG 1 8 (hashFrameLen C + 6*expFrameLen C)

theorem packShape : ShapeX 0 (.nop 3) (.nop 3) (packPost C) 2
    (100*(C.pH.keyLen + W C + C.P.width + 1)) where
  lf_setup := trivial
  cf_setup := rfl
  wf_setup := trivial
  ng_core := rfl
  wf_core := trivial
  tbC_core := by decide
  tbD_core := by decide
  lf_post := ⟨trivial, lf_outG _ _ _, trivial, DHM.lf_dropN _ _, ElGamalM.ElG.lf_moveN _ _ _,
    ElGamalM.ElG.lf_moveN _ _ _, lf_outG _ _ _, lf_outG _ _ _⟩
  cf_post := cf_seq (by rfl) (cf_seq (cf_outG _ _ _) (cf_seq (by rfl)
    (cf_seq (NumberKit.coinFree_dropN _ _) (cf_seq (NumberKit.coinFree_moveN _ _ _)
      (cf_seq (NumberKit.coinFree_moveN _ _ _) (cf_seq (cf_outG _ _ _) (cf_outG _ _ _)))))))
  wf_post := ⟨trivial, wf_outG _ _ _, trivial, NumberKit.wf_dropN _ _, NumberKit.wf_moveN _ _ _,
    NumberKit.wf_moveN _ _ _, wf_outG _ _ _, wf_outG _ _ _⟩
  pc_pre := by decide
  pc_post := by
    simp only [packPost, pcount, pcount_outG, DHM.pcount_dropN, ElGamalM.ElG.pcount_moveN,
      expFrameLen, groupFrameLen, hashFrameLen]
    omega

noncomputable def keyPackM : Machine := machB 0 (.nop 3) (.nop 3) (packPost C) (nn C)

theorem run_keyPackM (s a sec pub : List Bool) (hs : s.length = C.pH.keyLen)
    (ha : a.length = expFrameLen C) (hsec : sec.length = 6*expFrameLen C)
    (hpub : pub.length = 4*groupFrameLen C) :
    (keyPackM C).run (s ++ a ++ sec ++ pub) = PMF.pure
      (encodeTuple [MultiTapeTM.frame s ++ pub, MultiTapeTM.frame s ++ sec]) := by
  have hk : C.pH.keyLen ≤ Sz C := by unfold Sz; omega
  have hw := width_le_Sz C
  have hi : (s ++ a ++ sec ++ pub).length ≤ nn C := by
    simp only [List.length_append, hs, ha, hsec, hpub, expFrameLen, groupFrameLen, W, DHImpl.W, nn, Nb]
    omega
  rw [keyPackM, run_machBX_zero_of_le (packShape C) _ _ hi]
  let start := Function.update (inputStore (0 : Fin 42) (s ++ a ++ sec ++ pub)) 2 []
  change PMF.pure (run _ (run (.nop 3) (run (.nop 3) start)) 1) = _
  simp only [run_nop, packPost, run_seq, run_prim, Prim.apply]
  have h0 : start 0 = s ++ (a ++ (sec ++ pub)) := by simp [start, inputStore, List.append_assoc]
  have h7 : start 7 = [] := by simp [start, inputStore]
  have h1 : start 1 = [] := by simp [start, inputStore]
  rw [run_outG (o := 7) (a := 10) (by decide) _ _ (by simp [h0, hs]), NumberKit.run_dropN,
    NumberKit.run_moveN (o := 8) (by decide), NumberKit.run_moveN (o := 7) (by decide)]
  have tS : (s ++ (a ++ (sec ++ pub))).take C.pH.keyLen = s := by rw [← hs, List.take_left]
  have dS : (s ++ (a ++ (sec ++ pub))).drop C.pH.keyLen = a ++ (sec ++ pub) := by rw [← hs, List.drop_left]
  have dA : (a ++ (sec ++ pub)).drop (expFrameLen C) = sec ++ pub := by rw [← ha, List.drop_left]
  have tE : (sec ++ pub).take (6*expFrameLen C) = sec := by rw [← hsec, List.take_left]
  have dE : (sec ++ pub).drop (6*expFrameLen C) = pub := by rw [← hsec, List.drop_left]
  have hf : (MultiTapeTM.frame s).length = hashFrameLen C := by simp [hashFrameLen, hs]
  have tP : pub.take (4*groupFrameLen C) = pub := List.take_of_length_le hpub.le
  have lenP : (MultiTapeTM.frame s ++ pub).length = hashFrameLen C + 4*groupFrameLen C := by simp [hf, hpub]
  have lenS : (MultiTapeTM.frame s ++ sec).length = hashFrameLen C + 6*expFrameLen C := by simp [hf, hsec]
  rw [run_outG (a := 7) (by decide) _ _ (by simp [h0, h7, tS, dS, dA, dE, tP, lenP, hf, hpub])]
  rw [run_outG (a := 8) (by decide) _ _ (by simp [h0, h7, tS, dS, dA, tE, lenS, hf, hsec])]
  simp [h0, h1, h7, tS, dS, dA, tE, dE, tP, List.take_of_length_le lenP.le,
    List.take_of_length_le lenS.le, Prog.encodeTuple_cons, Prog.encodeTuple_nil]

theorem cost_keyPackM (t : ℕ) : (keyPackM C).cost ≤ KMX * X C t ^ 4 := by
  have hw : C.P.width ≤ X C t := by unfold X; omega
  have hk : C.pH.keyLen ≤ X C t := by unfold X; omega
  have h1 := one_le_X C t
  apply machCostX (packShape C)
  · decide
  · exact h1
  · omega
  · unfold W DHImpl.W; omega
  · have := nn_le C t; omega

end Foundations.CSM
