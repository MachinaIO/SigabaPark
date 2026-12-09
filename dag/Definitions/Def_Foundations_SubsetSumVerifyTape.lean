import Definitions.Def_Foundations_SubsetSumTape
import Definitions.Def_Foundations_NextBitInline
import CslibFrontier.Crypto.Computational.GoldreichLevin.Reduction

/-! Candidate verification for §3.7.2. The target and the entire list of
public weights are supplied on the input tape. Each candidate is checked
by modular accumulation and the first valid one is returned. -/
namespace Foundations.SubsetSumVerifyTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Cslib.Crypto.GoldreichLevin ModArith

def weights (w : ℕ) {n q : ℕ} (a : Fin n → ZMod q) := (List.ofFn (fun i => toBits w (a i).val)).flatten
def batch {n : ℕ} (xs : List (BitString n)) := (xs.map List.ofFn).flatten
def load (w : ℕ) : Prog 20 := .prim (.pop 0 7) ⨾ .prim (.snocHead 1 7) ⨾ .prim (.clear 5) ⨾ NumberKit.moveN 5 6 w
def scan (w : ℕ) : ℕ → Prog 20
  | 0 => nop 0
  | n+1 => load w ⨾ mmAdd ⨾ scan w n
def start (w : ℕ) : Prog 20 := .prim (.clear 1) ⨾ .prim (.copy 6 8) ⨾ putW 4 (toBits w 0)
def search (w n : ℕ) : ℕ → Prog 20
  | 0 => putW 1 (List.replicate n false)
  | m+1 => start w ⨾ scan w n ⨾ .prim (.eq 2 4 7) ⨾ .ifBit 7 (nop 1) (search w n m)

def init (w n q : ℕ) : Prog 20 := NumberKit.moveN 2 0 w ⨾ NumberKit.moveN 8 0 (n*w) ⨾ putW 3 (toBits w q)
def program (w n q m : ℕ) := init w n q ⨾ search w n m
noncomputable def machine (w n q m : ℕ) := (program w n q m).toMachine 0 1 (w+n*w+m*n)

def Clean (s : Store 20) := ∀ i : Fin 20, 9≤ i.val → s i=[]
theorem keep {s : Store 20} (hc : Clean s) {j : Fin 20} (hj : j.val<9) (u : List Bool) :
    Clean (Function.update s j u) := by
  intro i hi
  have h : i≠j := fun e => by subst j; omega
  simpa [Function.update_of_ne h] using hc i hi

theorem scan_law {w q : ℕ} [NeZero q] (hw : 2*q≤2^w) :
    ∀ (n : ℕ) (a : Fin n → ZMod q) (x : BitString n) (s : Store 20) (rest : List Bool) (z : ZMod q),
    s 0=List.ofFn x++rest → s 3=toBits w q → s 4=toBits w z.val → s 6=weights w a → Clean s →
    let v := run (scan w n) s
    v 0=rest ∧ v 1=s 1++List.ofFn x ∧ v 2=s 2 ∧ v 3=s 3 ∧
      v 4=toBits w (z+BitString.SubsetSum.hash a x).val ∧ v 8=s 8 ∧ Clean v := by
  have qpos := NeZero.pos q
  have hq : q<2^w := by omega
  have wpos : 0<w := by cases w <;> simp_all <;> omega
  intro n
  induction n with
  | zero => intro a x s r z h0 h3 h4 h6 hc; simpa [scan,BitString.SubsetSum.hash] using And.intro (by simpa using h0 : s 0=r) (And.intro h4 hc)
  | succ n ih =>
    intro a x s rest z h0 h3 h4 h6 hc
    let t := run (load w) s
    have h0' : s 0=x 0::(List.ofFn (fun j => x j.succ)++rest) := by rw [h0,List.ofFn_succ]; rfl
    have h6' : s 6=toBits w (a 0).val ++ weights w (fun j => a j.succ) := by rw [h6,weights,List.ofFn_succ]; rfl
    have e : t = Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update s 0 (List.ofFn (fun j => x j.succ)++rest)) 7 [x 0]) 1 (s 1++[x 0])) 5 [])
        5 (toBits w (a 0).val)) 6 (weights w (fun j => a j.succ)) := by
      simp [t,load,run_seq,run_prim,Prim.apply,NumberKit.run_moveN (by decide : (5 : Fin 20) ≠ 6),h0',h6']
    have cleanT : Clean t := by rw [e]; repeat first | apply keep _ (by decide) | exact hc
    have h₃ : t 3=toBits w q := by simp [e,h3]
    have h₄ : t 4=toBits w z.val := by simp [e,h4]
    have h₅ : t 5=toBits w (a 0).val := by simp [e]
    have vq := toBits_lt_val hq
    have vz := toBits_lt_val (z.val_lt.trans hq)
    have va := toBits_lt_val ((a 0).val_lt.trans hq)
    let z' := z + if x 0 then a 0 else 0
    have up : run mmAdd t = Function.update t 4 (toBits w z'.val) := by
      rw [run_mmAdd _ cleanT (by intro he; have := congrArg List.length (h₃.symm.trans he); simp at this; omega)
        (by simpa [h₃,vq] using hw) (by simp [h₄,h₃]) (by simp [h₅,h₃])
        (by simpa [h₄,h₃,vz,vq] using z.val_lt) (by simpa [h₅,h₃,va,vq] using (a 0).val_lt)]
      have h7 : hd (t 7)=x 0 := by simp [e,hd]
      rw [h7]
      cases hx : x 0 <;> simp [z',hx,h₃,h₄,h₅,addModW,vq,vz,va,ZMod.val_add]
    rw [scan,run_seq,run_seq]
    change let v := run (scan w n) (run mmAdd t); _
    rw [up]
    have h := ih (fun j => a j.succ) (fun j => x j.succ) (Function.update t 4 (toBits w z'.val)) rest z' (by simp [e]) (by simp [e,h3]) (by simp)
      (by simp [e]) (keep cleanT (by decide : (4:Fin 20).val<9) _)
    simpa [e,List.ofFn_succ (f := x),BitString.SubsetSum.hash,Fin.sum_univ_succ,z',add_assoc,List.append_assoc] using h

theorem search_law {n q w : ℕ} [NeZero q] (hw : 2*q≤2^w) (a : Fin n → ZMod q) (t : ZMod q)
    (xs : List (BitString n)) (s : Store 20) (h0 : s 0=batch xs) (h2 : s 2=toBits w t.val)
    (h3 : s 3=toBits w q) (h8 : s 8=weights w a) (hc : Clean s) :
    run (search w n xs.length) s 1=List.ofFn (checkCandidates (BitString.SubsetSum.hash a) t xs) := by
  induction xs generalizing s with
  | nil =>
    simp [search,checkCandidates,run_putW,show (0 : BitString n)=(fun _ => false) from rfl,List.ofFn_const]
  | cons x xs ih =>
    let u := run (start w) s
    have eu : u=Function.update (Function.update (Function.update s 1 []) 6 (s 8)) 4 (toBits w 0) := by simp [u,start,run_seq,run_prim,Prim.apply,run_putW]
    have ⟨e0,e1,e2,e3,e4,e8,ec⟩ := scan_law hw n a x u (batch xs) 0 (by simpa [eu,batch] using h0)
      (by simp [eu,h3]) (by simp [eu]) (by simp [eu,h8]) (by rw [eu]; repeat first | apply keep _ (by decide) | exact hc)
    let v := run (scan w n) u
    let y := BitString.SubsetSum.hash a x
    have e4' : v 4=toBits w y.val := by simpa [v,y] using e4
    change v 2=u 2 at e2
    have eq : v 2=v 4 ↔ y=t := by
      rw [e2,e4']; simp only [eu,Function.update_of_ne (by decide : (2:Fin 20)≠4),Function.update_of_ne (by decide : (2:Fin 20)≠6),Function.update_of_ne (by decide : (2:Fin 20)≠1),h2]
      constructor
      · intro hh; have H := congrArg val hh; have hq := NeZero.pos q
        rw [toBits_lt_val (by have := t.val_lt; omega),toBits_lt_val (by have := y.val_lt; omega)] at H
        exact ZMod.val_injective q H.symm
      · rintro rfl; rfl
    simp only [List.length_cons,search,run_seq,run_prim,Prim.apply,run_ifBit,Function.update_self,hd,List.headD_cons,decide_eq_true_eq]
    change (if v 2=v 4 then run (nop 1) (Function.update v 7 [decide (v 2=v 4)]) else run (search w n xs.length) (Function.update v 7 [decide (v 2=v 4)])) 1=_
    by_cases he : y=t
    · rw [if_pos (eq.mpr he)]; simpa [checkCandidates,←show y=BitString.SubsetSum.hash a x from rfl,he,eu,v] using e1
    · rw [if_neg (fun e => he (eq.mp e))]
      rw [ih _ (by simpa using e0) (by simpa [v,eu,h2] using e2) (by simpa [eu,h3] using e3)
        (by simpa [eu,h8] using e8) (keep ec (by decide : (7:Fin 20).val<9) _)]
      simp [checkCandidates,←show y=BitString.SubsetSum.hash a x from rfl,he]

theorem scan_flags (w n : ℕ) : (scan w n).WF ∧ (scan w n).CoinFree := by
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    have L : (load w).WF := ⟨trivial,trivial,trivial,NumberKit.wf_moveN ..⟩
    have c := NumberKit.coinFree_moveN (5 : Fin 20) 6 w
    have d : mmAdd.CoinFree := rfl
    have e := ih.2
    refine ⟨⟨L,wf_of_wfB (by decide),ih.1⟩,?_⟩
    simpa [scan,load,CoinFree,coinFreeB] using And.intro c (And.intro d e)

theorem search_flags (w n m : ℕ) : (search w n m).WF ∧ (search w n m).CoinFree := by
  induction m with
  | zero => exact ⟨wf_putW ..,coinFree_putW ..⟩
  | succ m ih =>
    have s : (start w).WF := ⟨trivial,trivial,wf_putW ..⟩
    have a := coinFree_putW (4 : Fin 20) (toBits w 0)
    have b := (scan_flags w n).2
    have c := ih.2
    exact ⟨⟨s,(scan_flags ..).1,trivial,trivial,ih.1⟩,by simpa [search,start,nop,CoinFree,coinFreeB] using And.intro a (And.intro b c)⟩

theorem flags (w n q m : ℕ) : (program w n q m).WF ∧ (program w n q m).CoinFree := by
  have a := NumberKit.coinFree_moveN (2 : Fin 20) 0 w
  have b := NumberKit.coinFree_moveN (8 : Fin 20) 0 (n*w)
  have c := coinFree_putW (3 : Fin 20) (toBits w q)
  have d := (search_flags w n m).2
  exact ⟨⟨⟨NumberKit.wf_moveN ..,NumberKit.wf_moveN ..,wf_putW ..⟩,(search_flags ..).1⟩,
    by simpa [program,init,CoinFree,coinFreeB] using And.intro (And.intro a (And.intro b c)) d⟩

theorem law {n q w : ℕ} [NeZero q] (hw : 2*q≤2^w) (a : Fin n → ZMod q) (t : ZMod q)
    (xs : List (BitString n)) :
    (machine w n q xs.length).run (toBits w t.val ++ weights w a ++ batch xs) =
      PMF.pure (List.ofFn (checkCandidates (BitString.SubsetSum.hash a) t xs)) := by
  have len : (weights w a).length=n*w := by simp [weights,List.length_flatten,Function.comp_def]
  have lb : (batch xs).length=xs.length*n := by simp [batch,List.length_flatten,Function.comp_def]
  rw [machine,run_toMachine _ (flags ..).1 _ _ _ _ (by simp only [List.length_append,length_toBits,len,lb]; omega),law_eq_run_of_coinFree _ (flags ..).2,PMF.pure_map]
  simp only [program,init,run_seq,NumberKit.run_moveN (by decide : (2:Fin 20)≠0),
    NumberKit.run_moveN (by decide : (8:Fin 20)≠0),run_putW]
  apply congrArg PMF.pure
  apply search_law hw
  · simp [inputStore,List.append_assoc,←len]
  · simp [inputStore,List.append_assoc]
  · simp
  · simp [inputStore,List.append_assoc,←len]
  · repeat first | apply keep _ (by decide)
    intro i hi; have hn : i≠0 := fun e => by subst i; simp at hi
    simp [inputStore,hn]

end Foundations.SubsetSumVerifyTape
