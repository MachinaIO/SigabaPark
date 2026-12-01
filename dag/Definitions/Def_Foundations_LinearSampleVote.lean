import Definitions.Def_Foundations_IndependentVoteTape

namespace Foundations.LinearSampleVote
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP
open IndependentVote IndependentVoteTape MeasureTheory

abbrev W := List Bool
def mask {n : ℕ} (u : Finset (Fin n)) := List.ofFn fun i => decide (i∈u)
def scan : W → Prog 42
  | [] => nop 0
  | m::ms =>
    (if m then .ifBit 0 (.ifBlank 3 (.prim (.cons 3 true)) (.prim (.clear 3))) (nop 0) else nop 0)
      ⨾ .prim (.tail 0) ⨾ scan ms

def enc (b : Bool) : W := if b then [true] else []
def put (s : Store 42) (w : W) (b : Bool) := Function.update (Function.update s 0 w) 3 (enc b)
def total (ms xs : W) (b : Bool) := (List.zipWith Bool.and ms xs).foldl Bool.xor b

theorem scan_run (ms xs rest : W) (h : ms.length=xs.length) (s : Store 42) (b : Bool) :
    run (scan ms) (put s (xs++rest) b)=put s rest (total ms xs b) := by
  induction ms generalizing xs s b with
  | nil => have e : xs=[] := List.length_eq_zero_iff.mp h.symm;subst xs;simp [scan,total,run_nop]
  | cons m ms ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have step := ih xs (by simpa using h) s (xor b (m && x))
      cases m <;> cases x <;> cases b <;>
        simpa [scan,run_seq,run_ifBit,run_ifBlank,run_nop,run_prim,Prim.apply,put,enc,total,
          Function.update_comm (show (0:Fin 42)≠3 by decide)] using step

def collect (ms : W) : ℕ → Prog 42
  | 0 => nop 0
  | t+1 => scan ms ⨾ .ifBlank 3 (.prim (.cons 5 false)) (.prim (.cons 5 true)) ⨾ .prim (.clear 3) ⨾ collect ms t

theorem collect_run (ms : W) (rows : List W) (h : ∀ w∈rows,w.length=ms.length) (s : Store 42) :
    let a := run (collect ms rows.length) (put s rows.flatten false)
    a 5=(rows.map (fun w => total ms w false)).reverse++s 5 ∧ a 9=s 9 ∧ a 10=s 10 := by
  induction rows generalizing s with
  | nil => simp [collect,run_nop,put,Function.update_apply]
  | cons w ws ih =>
    let b := total ms w false
    let s' := Function.update s 5 (b :: s 5)
    have step := ih (fun z hz => h z (.tail w hz)) s'
    simp only [List.length_cons,List.flatten_cons,collect,run_seq,scan_run ms w ws.flatten (h w (.head ..)).symm]
    have e : run (.prim (.clear 3)) (run (.ifBlank 3 (.prim (.cons 5 false)) (.prim (.cons 5 true)))
        (put s ws.flatten b)) = put s' ws.flatten false := by
      funext i
      cases hb : b <;> simp [put,enc,s',hb,run_ifBlank,run_prim,Prim.apply,Function.update_apply]
      all_goals split_ifs <;> simp_all
    change _ at step
    rw [show total ms w false=b from rfl,e]
    simpa [s',b,List.reverse_cons,List.append_assoc,Function.update_apply] using step

def code (ms : W) (t : ℕ) := collect ms t ⨾ .prim (.copy 0 5) ⨾ IndependentVoteTape.code t
noncomputable def machine (ms : W) (t : ℕ) := pM (code ms t) (ms.length*t)

theorem flags (ms : W) (t : ℕ) : (code ms t).LoopFree ∧ (code ms t).CoinFree := by
  have H : (scan ms).LoopFree ∧ (scan ms).coinFreeB := by
    induction ms with
    | nil => simp [scan,nop,LoopFree,coinFreeB]
    | cons m ms ih => cases m <;> simp [scan,nop,LoopFree,coinFreeB,ih.1,ih.2]
  have C : (collect ms t).LoopFree ∧ (collect ms t).coinFreeB := by
    induction t with
    | zero => simp [collect,nop,LoopFree,coinFreeB]
    | succ t ih => simp [collect,LoopFree,coinFreeB,H.1,H.2,ih.1,ih.2]
  have V := IndependentVoteTape.flags t
  unfold CoinFree at V
  simp [code,LoopFree,CoinFree,coinFreeB,C.1,C.2,V.1,V.2]

theorem law (ms : W) (rows : List W) (h : ∀ w∈rows,w.length=ms.length) :
    (machine ms rows.length).run rows.flatten = PMF.pure [majority (rows.map fun w => total ms w false)] := by
  let s := inputStore (0:Fin 42) rows.flatten
  have init : put s rows.flatten false=s := by
    funext i;by_cases h0 : i=0 <;> by_cases h3 : i=3 <;> simp_all [put,s,enc,inputStore,Function.update_apply]
  have H := collect_run ms rows h s
  rw [init] at H
  let a := run (collect ms rows.length) s
  let votes := (rows.map fun w => total ms w false).reverse
  change a 5=votes++[] ∧ a 9=[] ∧ a 10=[] at H
  simp only [List.append_nil] at H
  let v := Function.update a 0 (a 5)
  have hv : v 0=votes := by simp [v,H.1]
  have hl : votes.length=rows.length := by simp [votes]
  have T := tally_run votes v hv
  rw [hl] at T
  simp [v,Function.update_apply,H.2.1,H.2.2] at T
  have size := CBC.length_flatten_of ms.length rows h
  rw [machine,run_pM _ (flags ..).1 (flags ..).2 _ _ (by rw [size,Nat.mul_comm]),code,run_seq,run_seq,run_prim,IndependentVoteTape.code,run_seq]
  change PMF.pure (run (compareCounts rows.length) (run (tally rows.length) v) 41)=_
  rw [cmp_run _ _ (T.2.trans_le (List.count_le_length.trans hl.le)),T.1,T.2]
  simp [IndependentVoteTape.majority,votes]

theorem cost (ms : W) (t : ℕ) : (machine ms t).cost≤KM*((12*ms.length+30)*(t+1))^2 := by
  have hs : pcount (scan ms)≤9*ms.length+1 := by
    induction ms with
    | nil => simp [scan,nop,pcount]
    | cons m ms ih => cases m <;> simp [scan,nop,pcount] <;> omega
  have h : pcount (collect ms t)≤(9*ms.length+8)*t+1 := by
    induction t with
    | zero => simp [collect,nop,pcount]
    | succ t ih => simp [collect,pcount,Nat.mul_succ];omega
  have h' : pcount (tally t) ≤ 5*t+1 ∧ pcount (compareCounts t) ≤ 10*t+5 := by
    clear h hs
    induction t with
    | zero => simp [tally,compareCounts,nop,pcount,pcount_putW]
    | succ t ih => simp [tally,compareCounts,pcount,pcount_putW];omega
  apply (cost_pM_le _ (flags ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [code,IndependentVoteTape.code,pcount] at *
  nlinarith

def pair {n : ℕ} (x y : Fin n → Bool) := List.ofFn x ++ List.ofFn y

theorem total_pair {n : ℕ} (u v : Finset (Fin n)) (x y : Fin n → Bool) :
    total (mask u++mask v) (pair x y) false=xor (parity u x) (parity v y) := by
  have fold (ws : W) (b : Bool) : ws.foldl Bool.xor b = xor b (ws.foldl Bool.xor false) := by
    induction ws generalizing b with
    | nil => simp
    | cons a ws ih => simp only [List.foldl_cons];rw [ih (xor b a),ih (xor false a)];cases a <;> cases b <;> simp
  unfold total pair mask parity
  rw [List.zipWith_append (by simp : (List.ofFn fun i => decide (i∈u)).length=(List.ofFn x).length)]
  have zip (d : ℕ) (a b : Fin d → Bool) : List.zipWith Bool.and (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => a i && b i) := by
    induction d with
    | zero => simp
    | succ d ih => simp [List.ofFn_succ,List.zipWith,ih]
  simp only [zip,List.foldl_append]
  apply fold

theorem success (n k t : ℕ) (ht : 0<t) (cipher : (Fin k → Bool) → BlockCipher.Perms n)
    (key : Fin k → Bool) (u v : Finset (Fin n)) (s : Finset (Fin k)) (ε : ℝ) (hε : 0≤ε)
    (bias : 1/2+ε ≤ (uniform n).real {x | linearVote (cipher key) u v x=parity s key}) :
    let ms := mask u++mask v
    (machine ms t).cost≤KM*((12*(2*n)+30)*(t+1))^2 ∧
    1-Real.exp (-(t:ℝ)*ε^2/2) ≤ (Measure.pi (fun _ : Fin t => uniform n)).real
      {xs | (machine ms t).run (List.ofFn (fun i => pair (xs i) (cipher key (xs i)))).flatten=PMF.pure [parity s key]} := by
  intro ms
  refine ⟨by simpa [ms,mask,two_mul] using cost ms t,?_⟩
  let target := parity s key
  let vote := linearVote (cipher key) u v
  let good := {x | vote x=target}
  have missEq : miss vote target = goodᶜ.indicator (1 : (Fin n → Bool) → ℝ) := by
    funext x;by_cases e : vote x=target <;> simp [miss,good,Set.indicator,e]
  have hb : (∫ x, miss vote target x ∂uniform n)≤1/2-ε := by
    rw [missEq,integral_indicator_one (Set.toFinite _).measurableSet,measureReal_compl (Set.toFinite _).measurableSet,probReal_univ]
    change 1/2+ε ≤ (uniform n).real good at bias
    linarith
  have E := IndependentVoteTape.error n k t ht cipher key u v s ε hε hb
  have same (xs : Fin t → Fin n → Bool) :
      (machine ms t).run (List.ofFn (fun i => pair (xs i) (cipher key (xs i)))).flatten =
      (IndependentVoteTape.machine t).run (List.ofFn fun i => vote (xs i)) := by
    let rows := List.ofFn (fun i => pair (xs i) (cipher key (xs i)))
    have len : rows.length=t := by simp [rows]
    have eq := law ms rows (by intro w hw;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw;simp [pair,ms,mask])
    rw [len] at eq
    rw [IndependentVoteTape.law _ _ (by simp),eq]
    simp [ms,rows,List.map_ofFn,Function.comp_def,total_pair,vote,linearVote]
  simp_rw [same]
  let g := {xs : Fin t → Fin n → Bool | (IndependentVoteTape.machine t).run (List.ofFn fun i => vote (xs i))=PMF.pure [target]}
  change (Measure.pi _).real gᶜ ≤ _ at E
  rw [measureReal_compl (Set.toFinite _).measurableSet,probReal_univ] at E
  change _ ≤ (Measure.pi _).real g
  linarith
end Foundations.LinearSampleVote
