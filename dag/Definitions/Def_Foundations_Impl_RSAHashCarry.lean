import Definitions.Def_Foundations_Impl_RSAHashReduction
import Definitions.Def_Foundations_RSATDF_GenFinCost

/-! # Framing the RSA challenge for a collision finder
A five-tape formatter merges the residue frames at their common boundary,
frames the complete finder input and retains a second copy of the public key. -/

namespace Foundations.RSAHashCarry
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open RSA NumberKit RSAHashReduction

def source (rp : RSA.Params) := encodeTuple (paramsWords rp)
def target (rp : RSA.Params) (B sec : ℕ) := MultiTapeTM.frame (CRHash.paramsWord (RSAHashWords.params (low rp) B sec))

def prog (src dst : List Bool) (W : ℕ) : Prog 5 :=
  dropN 0 src.length ⨾ moveN 2 0 (2*W) ⨾ .prim (.tail 0) ⨾ moveN 2 0 (2*W+1) ⨾
  .prim (.copy 3 2) ⨾ emitW 4 dst ⨾ moveN 4 3 (4*W+1) ⨾ frameMoveN 1 4 (dst.length+4*W+1) ⨾
  .prim (.snoc 1 false) ⨾ moveN 1 2 (4*W+1)

def count (src dst : List Bool) (W : ℕ) :=
  (src.length+1)+((2*(2*W)+1)+(1+((2*(2*W+1)+1)+(1+((dst.length+1)+((2*(4*W+1)+1)+
    ((3*(dst.length+4*W+1)+1)+(1+(2*(4*W+1)+1)))))))))

def inCap (src : List Bool) (W : ℕ) := src.length+4*W+2
def outCap (dst : List Bool) (W : ℕ) := 2*(dst.length+4*W+1)+1+(4*W+1)

noncomputable def mach (src dst : List Bool) (W : ℕ) :=
  progMachine (prog src dst W) (inCap src W) (count src dst W)

private theorem pb (src dst : List Bool) (W : ℕ) : PB (prog src dst W) (count src dst W) :=
  (pb_dropN _ _).seq ((pb_moveN _ _ _).seq ((pb_prim _).seq ((pb_moveN _ _ _).seq
    ((pb_prim _).seq ((pb_emitW _ _).seq ((pb_moveN _ _ _).seq ((pb_frameMoveN _ _ _).seq
      ((pb_prim _).seq (pb_moveN _ _ _)))))))))

private theorem wf (src dst : List Bool) (W : ℕ) : (prog src dst W).WF :=
  ⟨wf_dropN _ _,wf_moveN _ _ _,trivial,wf_moveN _ _ _,trivial,wf_emitW _ _,wf_moveN _ _ _,
    wf_frameMoveN _ _ _,trivial,wf_moveN _ _ _⟩

private theorem cf (src dst : List Bool) (W : ℕ) : (prog src dst W).CoinFree := by
  simp only [prog,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true]
  exact ⟨coinFree_dropN _ _,coinFree_moveN _ _ _,trivial,coinFree_moveN _ _ _,trivial,coinFree_emitW _ _,
    coinFree_moveN _ _ _,coinFree_frameMoveN _ _ _,trivial,coinFree_moveN _ _ _⟩

private theorem at_run (src dst a b : List Bool) (W : ℕ) (ha : a.length=W) (hb : b.length=W) :
    (mach src dst W).run (src ++ (MultiTapeTM.frame a ++ MultiTapeTM.frame b)) =
      PMF.pure (MultiTapeTM.frame (dst ++ MultiTapeTM.frame (a++b)) ++ MultiTapeTM.frame (a++b)) := by
  have ha' : (frameBody a).length=2*W := by simp [DLHashMach.length_frameBody,ha]
  have hb' : (MultiTapeTM.frame b).length = 2*W+1 := by simp [length_frame,hb]
  let k := MultiTapeTM.frame (a++b)
  have hk : k.length=4*W+1 := by simp [k,length_frame,ha,hb]; omega
  have hka : frameBody a ++ MultiTapeTM.frame b = k := by simp [k,RSATDF.FSI.frame_append_eq]
  let u := dst++k
  have hu : u.length=dst.length+4*W+1 := by simp [u,hk]; omega
  rw [mach,run_progMachine _ (wf _ _ _) (cf _ _ _) (pb _ _ _) _ (by
    simp [inCap,length_frame,ha,hb]; omega)]
  simp only [prog,run_seq,run_dropN,run_moveN (by decide : (2:Fin 5)≠0),run_tail,run_copy,
    run_emitW,run_moveN (by decide : (4:Fin 5)≠3)]
  simp only [inputStore,Function.update_self,List.drop_left]
  simp (config := {decide := true}) only [Function.update_of_ne,ne_eq,not_false_eq_true,List.nil_append,
    Function.update_self]
  rw [show MultiTapeTM.frame a ++ MultiTapeTM.frame b = frameBody a ++ (false :: MultiTapeTM.frame b) by
    simp [frame_eq,List.append_assoc]]
  have ht : (frameBody a ++ false :: MultiTapeTM.frame b).take (2*W) = frameBody a := by rw [← ha',List.take_left]
  have hd : (frameBody a ++ false :: MultiTapeTM.frame b).drop (2*W) = false :: MultiTapeTM.frame b := by rw [← ha',List.drop_left]
  simp only [ht,hd,List.tail_cons,List.take_of_length_le hb'.le,hka,List.take_of_length_le hk.le]
  rw [run_frameMoveN (by decide : (1:Fin 5)≠4) _ _ (by simp [←hu,u])]
  simp (config := {decide := true}) [run_prim,Prim.apply,run_moveN (by decide : (1:Fin 5)≠2),
    ← hu,u,←frame_eq,k,List.append_assoc]
  congr 2
  all_goals rw [List.take_of_length_le (by simp [length_frame,ha,hb] <;> omega)]

theorem pre (rp : RSA.Params) (B sec : ℕ) :
    Pre rp B sec (outCap (target rp B sec) (2*rp.primeBits))
      (mach (source rp) (target rp B sec) (2*rp.primeBits)) := by
  intro n y _ _
  have h := at_run (source rp) (target rp B sec) (natWord (2*rp.primeBits) n)
    (natWord (2*rp.primeBits) y) (2*rp.primeBits) (by simp [natWord]) (by simp [natWord])
  constructor
  · simpa [rsaWord,source,paramsWords,key,inputA,target,Prog.encodeTuple_cons,Prog.encodeTuple_nil,
      RSATDF.MachCommon.natWord_eq_toBits,List.append_assoc] using h
  · simp [outCap,inputA,key,target,Prog.encodeTuple_cons,Prog.encodeTuple_nil,length_frame]; omega

def budget (src dst : List Bool) (W : ℕ) :=
  let S := 60*count src dst W+4
  progClock (inCap src W) (count src dst W) + 6*S*3^5*(24+S)

theorem cost (src dst : List Bool) (W : ℕ) : (mach src dst W).cost ≤ budget src dst W := by
  have lf : (prog src dst W).LoopFree :=
    ⟨DHM.lf_dropN _ _,RSATDF.Gen.lf_moveN' _ _ _,trivial,RSATDF.Gen.lf_moveN' _ _ _,trivial,
      DHM.lf_emitW _ _,RSATDF.Gen.lf_moveN' _ _ _,DHM.lf_frameMoveN _ _ _,trivial,RSATDF.Gen.lf_moveN' _ _ _⟩
  have hs := DHM.size_le_of_loopFree lf
  have hc : pcount (prog src dst W)=count src dst W := by
    simp [prog,count,pcount,DHM.pcount_dropN,RSATDF.Gen.pcount_moveN',DHM.pcount_emitW,DHM.pcount_frameMoveN]
  rw [hc] at hs
  have ht : Nat.size ((prog src dst W).size+4) ≤ (prog src dst W).size+4 :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  rw [mach,cost_progMachine]
  simp only [budget,Machine.entryBits,Nat.size_zero,pow_zero,mul_one]
  gcongr <;> omega

end Foundations.RSAHashCarry
