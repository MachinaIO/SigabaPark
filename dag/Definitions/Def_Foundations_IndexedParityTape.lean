import Definitions.Def_Foundations_HashAuthTape
import Definitions.Def_Foundations_Impl_CBC
import Definitions.Def_Foundations_PRFOutputBlocksReduction

/-! # A tape checker for a scheduled sequence of indexed PRF replies
Reads a framed PRG challenge, XORs each fixed-width block into an accumulator,
and returns one bit testing equality of the accumulator to zero. -/
namespace Foundations.IndexedParityTape
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing
open GlueP ElGamalM GGMHM

abbrev Blk (n : ℕ) := Cslib.BitString n
def zeroW (n : ℕ) := PRF.funWord (0 : Blk n)
def step (n : ℕ) : Prog 42 := .prim (.clear 4) ⨾ mvL 4 2 n ⨾ .prim (.carry OTP.xorOp 3 4)
def scan (n : ℕ) : ℕ → Prog 42
  | 0 => .prim (.eq 3 5 41)
  | t+1 => step n ⨾ scan n t

theorem xor (n : ℕ) (a b : Blk n) :
    OTP.xorWord (PRF.funWord a) (PRF.funWord b) = PRF.funWord (a+b) := by
  have h := CBC.wordFun_xorWord_funWord (PRF.funWord a) (PRF.funWord_length a) b
  rw [PRF.wordFun_funWord,add_comm] at h
  rw [← h]
  have eq (w : List Bool) (hl : w.length=n) : PRF.funWord (PRF.wordFun n w)=w := by
    subst n; exact PRF.funWord_wordFun w
  exact (eq _ (by simp [PRF.funWord])).symm

theorem scan_run (n : ℕ) (xs : List (Blk n)) (s : Store 42) (a : Blk n)
    (hs : s 2 = xs.flatMap PRF.funWord) (ha : s 3 = PRF.funWord a) (hz : s 5 = zeroW n) :
    run (scan n xs.length) s 41 = [decide (a+xs.sum=0)] := by
  induction xs generalizing s a with
  | nil =>
    have eq : PRF.funWord a = zeroW n ↔ a=0 :=
      ⟨fun e => by simpa [zeroW,PRF.wordFun_funWord] using congrArg (PRF.wordFun n) e, fun e => by simp [e,zeroW]⟩
    simp [scan,run_prim,Prim.apply,ha,hz,eq]
  | cons b bs ih =>
    rw [List.length_cons,scan,run_seq]
    have h := ih (run (step n) s) (a+b)
    rw [List.flatMap_cons] at hs
    have sz := PRF.funWord_length b
    have take : ((PRF.funWord b) ++ bs.flatMap PRF.funWord).take n = PRF.funWord b := List.take_left' sz
    have drop : ((PRF.funWord b) ++ bs.flatMap PRF.funWord).drop n = bs.flatMap PRF.funWord := List.drop_left' sz
    have h' := h (by simp [step,run_seq,run_prim,Prim.apply,run_mvL (by decide : (4:Fin 42)≠2),hs,drop])
      (by simpa [step,run_seq,run_prim,Prim.apply,run_mvL (by decide : (4:Fin 42)≠2),hs,ha,take,OTP.xorWord] using xor n a b)
      (by simp [step,run_seq,run_prim,Prim.apply,run_mvL (by decide : (4:Fin 42)≠2),hz])
    rw [h', List.sum_cons, add_assoc]

def lim (p : PRG.Params) := 2*((PRG.paramsWord p).length+p.outLen)+2
def core (p : PRG.Params) (n t : ℕ) : Prog 42 :=
  rdL 0 39 (lim p+1) [1,2] ⨾ putW 3 (zeroW n) ⨾ putW 5 (zeroW n) ⨾ scan n t

theorem flags (p : PRG.Params) (n t : ℕ) : (core p n t).LoopFree ∧ (core p n t).CoinFree := by
  have sc : (scan n t).LoopFree ∧ (scan n t).CoinFree := by
    induction t with
    | zero => exact ⟨trivial,rfl⟩
    | succ t ih =>
      exact ⟨⟨⟨trivial,lf_mvL ..,trivial⟩,ih.1⟩,SchnorrM.SchnorrImpl.cf_seq
        (SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..) rfl)) ih.2⟩
  exact ⟨⟨lf_rdL ..,loopFree_putW ..,loopFree_putW ..,sc.1⟩,SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..)
    (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) sc.2))⟩

noncomputable def machine (p : PRG.Params) (n t : ℕ) := boundedM (core p n t) (lim p)

theorem machine_run (p : PRG.Params) (n t : ℕ) (hp : p.outLen=t*n) (f : Fin t → Blk n) :
    (machine p n t).run (PRG.challengeWord p ((List.ofFn f).flatMap PRF.funWord)) =
      PMF.pure [decide ((List.ofFn f).sum = 0)] := by
  let ys := (List.ofFn f).flatMap PRF.funWord
  have len : ys.length = t*n := by simp [ys,List.length_flatMap,PRF.funWord,List.sum_ofFn,Function.comp_def]
  have size : (PRG.challengeWord p ys).length ≤ lim p := by simp [PRG.challengeWord,lim,GGM.length_encodeTuple',len,hp];omega
  rw [machine,run_boundedM _ (flags ..).1 (flags ..).2,List.take_of_length_le (Nat.le_succ_of_le size)]
  apply congrArg PMF.pure
  change run (core p n t) (inputStore 0 (encodeTuple [PRG.paramsWord p,ys])) 41 = _
  rw [core,run_seq,run_rdL_input [1,2] (by unfold Reserved; decide) (lim p+1) [PRG.paramsWord p,ys] rfl
    (by intro w hw; simp at hw; rcases hw with rfl|rfl <;> simp [lim,len,hp] <;> omega)
    _ (by simp [inputStore]) (by simp [inputStore])
    (by intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [inputStore])
    (by intro i hi h0; simp [inputStore,h0]), run_seq,run_putW,run_seq,run_putW]
  simpa only [List.length_ofFn,zero_add] using scan_run n (List.ofFn f) _ 0
    (by simp [ld,updApp,ys]) (by simp [zeroW]) (by simp)

end Foundations.IndexedParityTape
