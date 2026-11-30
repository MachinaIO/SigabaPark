import Definitions.Def_Foundations_ThresholdPaddedPort

/-! # Gate the signing channel on session activation and message length -/
namespace Foundations.ThresholdSigningGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine EtMR ElGamalM
open GenericThresholdSig (Word)

def mark (lens : Finset ℕ) (i : ℕ) : Prog 42 := if i∈lens then .prim (.snoc 30 true) else Prog.nop 30

def scan (lens : Finset ℕ) : ℕ → ℕ → Prog 42
  | i,0 => .prim (.clear 39) ⨾ mark lens i
  | i,t+1 => .ifBlank 39 (mark lens i) (.prim (.tail 39) ⨾ scan lens (i+1) t)

def gate (lens : Finset ℕ) (T : ℕ) : Prog 42 := .ifBlank 2 (.prim (.clear 39))
  (.ifBit 2 (.prim (.clear 39)) (scan lens 0 T))

def allowed (lens : Finset ℕ) (q st : Word) : Bool :=
  match st with | false::_ => decide (q.length∈lens) | _ => false

theorem scan_run (lens : Finset ℕ) (i t : ℕ) (q : Word) (s : Store 42) (h39 : s 39=[]) (h30 : s 30=[])
    (hq : q.length≤t) :
    run (scan lens i t) (Function.update s 39 q)=Function.update s 30 (if i+q.length∈lens then [true] else []) := by
  have doneMark (j : ℕ) : run (mark lens j) s=Function.update s 30 (if j∈lens then [true] else []) := by
    by_cases h : j∈lens
    · simp [mark,h,run_prim,Prim.apply,h30]
    · simpa [mark,h,run_nop,h30] using (Function.update_eq_self 30 s).symm
  have z : Function.update s 39 []=s := h39 ▸ Function.update_eq_self 39 s
  induction t generalizing i q with
  | zero =>
    obtain rfl : q=[] := List.length_eq_zero_iff.mp (by omega)
    simp [scan,run_seq,run_prim,Prim.apply,Function.update_idem,z,doneMark]
  | succ t ih =>
    cases q with
    | nil => simp [scan,run_ifBlank,z,h39,doneMark]
    | cons a q =>
      simp only [scan,run_ifBlank,Function.update_self,List.cons_ne_nil,if_false,run_seq,run_prim,Prim.apply,
        List.tail_cons,Function.update_idem,List.length_cons]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (i+1) q (by simpa using hq)

theorem gate_run (lens : Finset ℕ) (T : ℕ) (q st : Word) (hq : q.length≤T) :
    run (gate lens T) (Function.update (lv [] st) 39 q)=
      Function.update (lv [] st) 30 (if allowed lens q st then [true] else []) := by
  cases st with
  | nil => simp [gate,run_ifBlank,run_prim,Prim.apply,lv,allowed,Function.update_idem];funext i;fin_cases i <;> rfl
  | cons b st =>
    cases b with
    | false =>
      rw [gate,run_ifBlank,if_neg (by simp [lv]),run_ifBit,if_neg (by simp [lv,hd]),scan_run _ _ _ _ _
        (by simp [lv]) (by simp [lv]) hq]
      by_cases h : q.length∈lens <;> simp [allowed,h]
    | true =>
      simp [gate,run_ifBlank,run_ifBit,run_prim,Prim.apply,hd,lv,allowed,Function.update_idem]
      funext i;fin_cases i <;> rfl

theorem bounds (lens : Finset ℕ) (T : ℕ) :
    (gate lens T).LoopFree ∧ (gate lens T).CoinFree ∧ (gate lens T).pcount≤3*T+8 := by
  have markBound (i : ℕ) : (mark lens i).LoopFree ∧ (mark lens i).CoinFree ∧ (mark lens i).pcount=1 := by
    by_cases h : i∈lens <;> simp [mark,h,Prog.nop,LoopFree,CoinFree,coinFreeB,pcount]
  have sc (i t : ℕ) : (scan lens i t).LoopFree ∧ (scan lens i t).CoinFree ∧ (scan lens i t).pcount≤3*t+2 := by
    induction t generalizing i with
    | zero =>
      obtain ⟨a,b,c⟩ := markBound i
      exact ⟨⟨trivial,a⟩,SchnorrM.SchnorrImpl.cf_seq rfl b,by simp [scan,pcount,c]⟩
    | succ t ih =>
      obtain ⟨a,b,c⟩ := markBound i
      obtain ⟨d,e,f⟩ := ih (i+1)
      refine ⟨⟨a,trivial,d⟩,?_,?_⟩
      · simpa only [scan,CoinFree,coinFreeB,Bool.true_and,Bool.and_eq_true] using And.intro b e
      · simp [scan,pcount,c];omega
  obtain ⟨a,b,c⟩ := sc 0 T
  refine ⟨⟨trivial,trivial,a⟩,?_,?_⟩
  · simpa only [gate,CoinFree,coinFreeB,Bool.true_and] using b
  · simp [gate,pcount];omega

end Foundations.ThresholdSigningGate
