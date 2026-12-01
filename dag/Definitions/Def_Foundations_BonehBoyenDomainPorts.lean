import Definitions.Def_Foundations_BLSAdmission
import Definitions.Def_Foundations_IBE

/-! Domain admission for the selective and private IBE dispatchers.
Only permitted lengths are compiled, including length zero. No table of
identity or message words is stored. -/
namespace Foundations.BonehBoyen.DomainPorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib LamportTapeHandler GGMHM GlueP
open BLSRecognition
def mark : Prog 42 := .prim (.clear 41) ⨾ .prim (.cons 41 true)
def scan : List ℕ → Prog 42
  | [] => Prog.nop 0
  | n::ns => (.prim (.copy 9 0) ⨾ exactLen mark n) ⨾ scan ns
theorem flags (ns : List ℕ) : (scan ns).LoopFree ∧ (scan ns).CoinFree := by
  induction ns with
  | nil => exact ⟨trivial,rfl⟩
  | cons n ns h =>
    exact ⟨⟨⟨trivial,lf_exact (P:=mark) ⟨trivial,trivial⟩ n⟩,h.1⟩,
      EtMR.cf_seq2 (EtMR.cf_seq2 rfl (cf_exact (P:=mark) rfl n)) h.2⟩
theorem eval (ns : List ℕ) (s : Store 42) :
    run (scan ns) s 41=if (s 0).length∈ns then [true] else s 41 := by
  induction ns generalizing s with
  | nil => simp [scan]
  | cons n ns ih =>
    rw [scan,run_seq,ih,run_seq,run_prim,Prim.apply,run_exactLen]
    by_cases eq : (s 0).length=n <;> by_cases mem : (s 0).length∈ns <;>
      simp [eq,mem,mark,run_seq,run_prim,Prim.apply,Function.update_apply,List.mem_cons]
def list (lens : Finset ℕ) := lens.sort (·≤·)
noncomputable def test (lens : Finset ℕ) := boundedM (scan (list lens)) (list lens).sum

theorem law (lens : Finset ℕ) (w : List Bool) :
    (test lens).run w=PMF.pure (answer (decide (HasLen lens w))) := by
  let ns := list lens
  have hm (k : ℕ) (mem : k∈ns) : k≤ns.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) k mem
  have equiv : (w.take (ns.sum+1)).length∈ns ↔ w.length∈lens := by
    by_cases h : w.length≤ns.sum
    · rw [List.take_of_length_le (h.trans (Nat.le_succ _))];simp [ns,list]
    · have left : (w.take (ns.sum+1)).length∉ns := by intro hx;have := hm _ hx;simp [Nat.min_eq_left (by omega : ns.sum+1≤w.length)] at this
      have right : w.length∉lens := by intro hx;exact h (hm _ (by simpa [ns,list] using hx))
      exact ⟨fun x => (left x).elim,fun x => (right x).elim⟩
  rw [test,run_boundedM _ (flags _).1 (flags _).2,eval]
  change PMF.pure (if (w.take (ns.sum+1)).length∈ns then [true] else [])=_
  by_cases ok : HasLen lens w
  · rw [if_pos (equiv.2 ok)];simp [ok,answer]
  · rw [if_neg (fun h => ok (equiv.1 h))];simp [ok,answer]
noncomputable def recognizer (lens : Finset ℕ) : Recognizer (HasLen lens) := ⟨test lens,by intro w;rw [law];congr⟩
theorem cost (lens : Finset ℕ) :
    (test lens).cost≤(KM+6*3^42*65*241)*(4*(list lens).sum+8*(list lens).length+3)^2 := by
  have count (ns : List ℕ) : pcount (scan ns) ≤ 3*ns.sum+8*ns.length+1 := by
    induction ns with
    | nil => simp [scan,Prog.nop,pcount]
    | cons n ns ih => simp only [scan,pcount,count_exact,List.sum_cons,List.length_cons,mark] at *;omega
  apply (cost_boundedM_le _ (flags _).1 _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  have := count (list lens);omega
theorem admit (p : IBE.Params) (key : Bool) (N : ℕ) (S : ShamirRoot.Stage) (q no yes : List Bool)
    (fit : (encodeTuple [q,no,yes]).length≤N) :
    (BLSAdmission.stage (recognizer (if key then p.idLens else p.msgLens)) N S).M.run (encodeTuple [q,no,yes])=
      if (if key then IBE.IsId p q else IBE.IsMsg p q) then S.M.run yes else PMF.pure no := by
  rw [BLSAdmission.law _ _ _ _ _ _ fit]
  cases key <;> simp [IBE.IsId,IBE.IsMsg]
end Foundations.BonehBoyen.DomainPorts
