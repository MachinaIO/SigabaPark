import Definitions.Def_Foundations_Impl_GenericThresholdDecC
import Definitions.Def_Foundations_HashSign_HLoops

/-! # A uniformly bounded canonical PKE-decryption output adapter -/
namespace Foundations.GenericThresholdDecC.CanonicalMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM HashSignLoops
open GenericThresholdSig (Word)

def reject : Prog 42 := putW 41 (encodeTuple [[false]])
def check (T : ℕ) (ls : List ℕ) : Prog 42 :=
  .prim (.copy 2 0) ⨾ .prim (.tail 2) ⨾ unyN 1 2 T ⨾ lenTest 1 3 4 5 ls ⨾
    .ifBit 5 (frmN 41 0 T) reject
def code (T : ℕ) (ls : List ℕ) : Prog 42 := .ifBit 0 (check T ls) reject
noncomputable def machine (p : PKE.Params) (T : ℕ) := boundedM (code T (p.msgLens.sort (· ≤ ·))) T

theorem shape (T : ℕ) (ls : List ℕ) : (code T ls).LoopFree ∧ (code T ls).CoinFree := by
  have a := cf_unyN (1:Fin 42) 2 T
  have b := cf_lenTest (1:Fin 42) 3 4 5 ls
  have c := cf_frmN (41:Fin 42) 0 T
  have r := coinFree_putW (41:Fin 42) (encodeTuple [[false]])
  constructor
  · exact ⟨⟨trivial,trivial,lf_unyN ..,lf_lenTest ..,lf_frmN ..,loopFree_putW ..⟩,loopFree_putW ..⟩
  · simp only [Prog.CoinFree] at *
    simp [code,check,reject,Prog.coinFreeB, *]

theorem run_machine (p : PKE.Params) (T : ℕ) (w : Word) (hw : w.length ≤ T) :
    (machine p T).run w = PMF.pure (encodeTuple [canonical p w]) := by
  let ls := p.msgLens.sort (· ≤ ·)
  rw [machine,run_boundedM _ (shape ..).1 (shape ..).2,List.take_of_length_le (by omega)]
  cases w with
  | nil => simp [code,run_ifBit,inputStore,SigabaNeo.Tape.hd,reject,run_putW,canonical,PKE.decodeResult,PKE.encResult]
  | cons f m =>
    cases f with
    | false => simp [code,run_ifBit,inputStore,SigabaNeo.Tape.hd,reject,run_putW,canonical,PKE.decodeResult,PKE.encResult]
    | true =>
      have hm : m.length ≤ T := by simpa using (Nat.le_trans (Nat.le_succ _) hw)
      rw [code,run_ifBit,if_pos (by simp [inputStore,SigabaNeo.Tape.hd])]
      simp only [check,run_seq,run_prim,Prim.apply]
      rw [run_unyN (o:=1) (x:=2) (by decide) T _ (by simp [inputStore,hm])]
      rw [run_lenTest (y:=1) (z:=3) (g:=4) (m:=5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ls _ (by simp [inputStore]) (by simp [inputStore])]
      have eqm : (∃ l ∈ ls, List.replicate m.length true = List.replicate l true) ↔ PKE.IsMsg p m := by
        constructor
        · rintro ⟨l,hl,he⟩; have eq := congrArg List.length he; simp at eq; simpa [PKE.IsMsg,HasLen,eq,ls] using hl
        · intro h; exact ⟨m.length,by simpa [ls,PKE.IsMsg,HasLen] using h,rfl⟩
      by_cases h : PKE.IsMsg p m
      all_goals have ml : (m.length ∈ ls) ↔ PKE.IsMsg p m := by simp [ls,PKE.IsMsg,HasLen]
      · rw [run_ifBit,if_pos (by simp [SigabaNeo.Tape.hd,Function.update_apply,inputStore,eqm,ml,h]),run_frmN (by decide) T _ (by simpa [Function.update_apply,inputStore] using hw)]
        simp [Function.update_apply,inputStore,canonical,PKE.decodeResult,PKE.encResult,h,encodeTuple_single]
      · simp [run_ifBit,SigabaNeo.Tape.hd,Function.update_apply,inputStore,eqm,ml,h,reject,run_putW,canonical,PKE.decodeResult,PKE.encResult]

theorem deterministic (p : PKE.Params) (T : ℕ) : (machine p T).Deterministic :=
  deterministic_boundedM _ (shape ..).2 _

private theorem list_sum (ls : List ℕ) : (ls.map (fun x => x+8)).sum ≤ 8*(ls.map (fun x => 2*x+1)).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons];omega

theorem cost (p : PKE.Params) (T : ℕ) : (machine p T).cost ≤ (KM+6*3^42*65*241) *
    (100*(T+(encFinset p.msgLens).length+1))^2 := by
  apply (cost_boundedM_le _ (shape ..).1 _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  have e : (encFinset p.msgLens).length = ((p.msgLens.sort (· ≤ ·)).map (fun x => 2*x+1)).sum := by
    simp [encFinset,GGM.length_encodeTuple',List.map_map,Function.comp_def,unary]
  have h := list_sum (p.msgLens.sort (· ≤ ·))
  rw [e];simp [code,check,reject,pcount,pcount_lenTest,pcount_unyN,pcount_frmN,pcount_putW,GGM.length_encodeTuple'] at h ⊢;omega

end Foundations.GenericThresholdDecC.CanonicalMachine
