import Definitions.Def_Foundations_ParallelRuntimeTag
import Definitions.Def_Foundations_VerificationSigningPort

/-! Native PMAC block queries read their addresses from runtime tape data. -/
namespace Foundations.ParallelRuntimeQuery
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM GlueP
abbrev W := List Bool
def state (q a rem : W) : Store 7 := Inline.layout (m:=4) q a rem
def prepare (d n : ℕ) : Prog 7 := .ifBlank 2 (Prog.nop 6) (.prim (.cons 6 true)) ⨾
  mvL 5 2 d ⨾ frmN 4 5 d ⨾ NumberKit.emitW 4 (List.replicate n true)
def save (n : ℕ) : Prog 7 :=
  .ifBlank 6 (.prim (.clear 3)) (mvL 1 3 n) ⨾ .prim (.clear 4) ⨾ .prim (.clear 6)
def data (q a rem : W) (d n : ℕ) :=
  Function.update (Function.update (state q a (rem.drop d)) 6 (if rem=[] then [] else [true])) 4
    (MultiTapeTM.frame (rem.take d)++List.replicate n true)

theorem prep (q a rem : W) (d n : ℕ) : (prepare d n).run (state q a rem)=data q a rem d n := by
  simp only [prepare,run_seq,run_ifBlank]
  by_cases h : rem=[] <;> simp [h,state,Inline.layout,run_nop,run_prim,Prim.apply] <;>
    rw [run_mvL (by decide : (5:Fin 7)≠2),run_frmN (o:=4) (a:=5) (by decide) _ _ (by simp [Inline.layout]),NumberKit.run_emitW] <;>
    funext i <;> fin_cases i <;> simp [data,h,state,Inline.layout]
theorem post (q a rem y : W) (d n : ℕ) (hy : y.length≤n) :
    (save n).run (Function.update (data q a rem d n) 3 y)=
      state q (if rem=[] then a else a++y) (rem.drop d) := by
  by_cases h : rem=[] <;>
    simp [save,run_seq,run_ifBlank,run_prim,Prim.apply,data,h,run_mvL (by decide : (1:Fin 7)≠3),
      List.take_of_length_le hy,List.drop_eq_nil_of_le hy] <;>
    funext i <;> fin_cases i <;> simp [state,Inline.layout,h]
theorem flags (d n : ℕ) : (prepare d n).LoopFree ∧ (prepare d n).CoinFree ∧ (save n).LoopFree ∧ (save n).CoinFree := by
  have a := cf_mvL (5:Fin 7) 2 d
  have b := cf_frmN (4:Fin 7) 5 d
  have c := NumberKit.coinFree_emitW (4:Fin 7) (List.replicate n true)
  have e := cf_mvL (1:Fin 7) 3 n
  refine ⟨⟨⟨trivial,trivial⟩,lf_mvL ..,lf_frmN ..,DHM.lf_emitW ..⟩,?_,
    ⟨⟨trivial,lf_mvL ..⟩,trivial,trivial⟩,?_⟩ <;> simp only [CoinFree] at * <;>
    simp [prepare,save,CoinFree,coinFreeB,Prog.nop,a,b,c,e]
def pins : Fin 3 ↪ Fin 7 := ⟨fun i => ⟨i.val+3,by omega⟩,by intro a b e;apply Fin.ext;have := congrArg Fin.val e;dsimp at this;omega⟩
def cap (C d n : ℕ) := 2*(C+d+n+1)
noncomputable def clock (C d n : ℕ) := (prepare d n).timeBoundT (fun _ => cap C d n)+queryTime d n+(save n).timeBoundT (fun _ => cap C d n)
noncomputable def routine (C d n : ℕ) : Relay.FwdRoutine 7 1 := seqQ (.prog (prepare d n)) 0 pins (.prog (save n)) (clock C d n)

theorem native {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (C d n : ℕ) (q a rem : W)
    (hq : q.length≤C) (ha : a.length≤C) (hr : rem.length≤C) :
    Relay.FwdRuns O (routine C d n) (state q a rem) (fun u => (O (0,rem.take d) u).map fun z =>
      (state q (if rem=[] then a else a++z.1.take n) (rem.drop d),z.2)) := by
  have h := flags d n
  let x := state q a rem
  let y := data q a rem d n
  have hp : (XProg.prog (prepare d n)).law x=PMF.pure y := by
    simp [XProg.law,XProg.denote,denote_eq_run_of_coinFree _ h.2.1,x,y,prep]
  have mid (z : Store 7) (hz : z∈((XProg.prog (prepare d n)).law x).support) : z=y := by simpa [hp] using hz
  have r := fwdRuns_seq_query O (.prog (prepare d n)) (wf_of_lf _ h.1) (fun _ => cap C d n) 0 pins n d
    (fun _ => rem.take d) (.prog (save n)) (wf_of_lf _ h.2.2.1) (fun _ => cap C d n) x
    (by intro i;fin_cases i <;> simp [x,state,Inline.layout,cap] <;> omega)
    (by intro s hs;rw [mid s hs];exact ⟨rfl,List.length_take_le ..,rfl,rfl⟩)
    (by intro s hs w hw i;rw [mid s hs,show pins tOut=(3:Fin 7) from rfl];fin_cases i <;>
        simp [y,data,state,Inline.layout,cap,apply_ite List.length] <;> (try split) <;> simp_all <;> omega)
  convert r using 1 <;> try rfl
  funext u
  rw [hp,PMF.pure_bind,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _);funext z
  simp only [Function.comp_apply,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ h.2.2.2,ProbComp.eval_pure,PMF.pure_map]
  rw [show pins tOut=(3:Fin 7) from rfl,show y=data q a rem d n from rfl,post _ _ _ _ _ _ (List.length_take_le ..)]
end Foundations.ParallelRuntimeQuery
