import Definitions.Def_Foundations_IDHostTranscript
import Definitions.Def_Foundations_LamportKeysU
/-! # Fresh private coins and independent challenge banks for native replay -/
namespace Foundations.IDHostDraw
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM
open GGMHM GlueP ElGamalM ShamirRoot
open IDNamedFork (C)
open Probability.PMF
abbrev W := List Bool
def words {r h : ℕ} (v : Fin r → C h) := List.ofFn fun i => List.ofFn (v i)
theorem uniformWords (r h : ℕ) : Lamport.uniformWords h r=
    (uniformOfFintype (Fin r → C h)).map words := by
  rw [←iid_uniformOfFintype]
  induction r with
  | zero => simp [iid,Lamport.uniformWords,words]
  | succ r ih =>
    change (uniformWord h).bind _=_
    rw [iid,Probability.PMF.monad_bind_eq_bind,PMF.map_bind,show uniformWord h=(uniformOfFintype (C h)).map List.ofFn from rfl,PMF.bind_map]
    apply congrArg (PMF.bind _);funext a
    simp only [Function.comp_apply,ih,PMF.map_comp];congr 1;funext f
    simp [words,List.ofFn_succ,Function.comp_def]
def push (d : Fin 42) : Prog 42 := .prim (.copy d 41) ⨾ .prim (.clear 41)
def program (T r h B : ℕ) : Prog 42 :=
  coinsL 1 37 T ⨾ LamportKeysU.keys h r ⨾ push 2 ⨾ LamportKeysU.keys h r ⨾ push 3 ⨾ frmL 41 B [1,2,3,0]
def width (N T r h : ℕ) := N+T+r*(2*h+1)
theorem free (T r h B : ℕ) : (program T r h B).LoopFree :=
  ⟨lf_coinsL ..,LamportKeysU.lf ..,⟨trivial,trivial⟩,LamportKeysU.lf ..,⟨trivial,trivial⟩,lf_frmL ..⟩
noncomputable def stage (N T r h : ℕ) : Stage :=
  ⟨pM (program T r h (width N T r h)) N,_,cost_pM_le _ (free ..) _⟩
theorem execution (N T r h : ℕ) (x : W) (len : x.length≤N) :
    (stage N T r h).M.run x=(uniformWord T).bind fun bits =>
      (uniformOfFintype (Fin r → C h)).bind fun v => (uniformOfFintype (Fin r → C h)).map fun u =>
        encodeTuple [bits,IDChallengeBankTape.answers (List.ofFn v),IDChallengeBankTape.answers (List.ofFn u),x] := by
  rw [stage,run_pM_law _ (free ..) _ _ len,program,law_seq,law_coinsL (by decide) _ _ (by simp [inputStore]),
    PMF.bind_map,PMF.map_bind]
  apply bind_congr_on_support
  intro bits hb
  have ht := BitString.length_of_mem_support_uniformList hb
  simp only [Function.comp_apply,law_seq,PMF.map_bind]
  rw [LamportKeysU.law_keys _ _ _ (by rfl) (by rfl),uniformWords,PMF.bind_map,PMF.bind_map]
  apply bind_congr_on_support
  intro v _
  simp only [Function.comp_apply]
  rw [law_eq_run_of_coinFree (push 2) (by rfl),PMF.pure_bind]
  simp only [push,run_seq,run_prim,Prim.apply]
  rw [LamportKeysU.law_keys _ _ _ (by rfl) (by rfl),uniformWords,PMF.bind_map,PMF.bind_map]
  rw [←PMF.bind_pure_comp]
  apply bind_congr_on_support
  intro u _
  have wordEq (f : Fin r → C h) : encodeTuple (words f)=IDChallengeBankTape.answers (List.ofFn f) := by simp [words,IDChallengeBankTape.answers,List.map_ofFn,Function.comp_def]
  have bankLen (f : Fin r → C h) := IDForkBankWires.width (List.ofFn f)
  simp only [Function.comp_apply]
  rw [law_eq_run_of_coinFree (.prim (.copy (3:Fin 42) 41) ⨾ .prim (.clear 41)) (by rfl),PMF.pure_bind]
  simp only [push,run_seq,Function.comp_apply,law_eq_run_of_coinFree _ (show (Prog.prim (.copy (3:Fin 42) 41)).CoinFree from rfl),
    law_eq_run_of_coinFree _ (show (Prog.prim (.clear (41:Fin 42))).CoinFree from rfl),PMF.pure_bind,run_prim,Prim.apply,
    law_seq,law_eq_run_of_coinFree _ (cf_frmL ..),PMF.pure_map]
  rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro a ha;simp at ha;rcases ha with rfl|rfl|rfl|rfl <;>
      simp [inputStore,wordEq,IDForkBankWires.width,ht,width] <;> omega)]
  simp [inputStore,clrL,wordEq]
theorem cost (N T r h : ℕ) :
    (stage N T r h).bound=GGMHM.KM*(N+(3*T+1+(r*(8*h+3)+1+(2+(r*(8*h+3)+1+(2+(4*(5*width N T r h+2)+1))))))+1)^2 := by
  simp [stage,program,width,push,pcount,pcount_coinsL,LamportKeysU.count,pcount_frmL]
end Foundations.IDHostDraw
