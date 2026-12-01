import Definitions.Def_Foundations_ThresholdBLSSelectedHost

/-! Strip one public layer of tuple framing. Empty groups and the rejected empty
oracle answer both have their exact source serialization. -/
namespace Foundations.ThresholdBLSUnframe
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM NumberKit
abbrev Word := List Bool
def input (ts : List (Option Bool)) := ts.flatMap (Option.elim' [false] (fun b => [true,b]))
def tokens (xs : List Word) := xs.flatMap (fun x => x.map some++[none])
def step : Prog 42 := .ifBlank 0 (nop 41) (.prim (.pop 0 4) ⨾ .ifBit 4 (moveN 41 0 1) (nop 41))
def scan : ℕ → Prog 42
  | 0 => nop 41
  | n+1 => step ⨾ scan n
noncomputable def machine (B : ℕ) := pM (scan B) B
theorem exec (B : ℕ) (ts : List (Option Bool)) (s : Store 42) (ht : s 0=input ts) (fit : ts.length≤B) :
    run (scan B) s 41=s 41++ts.filterMap id := by
  induction B generalizing ts s with
  | zero => obtain rfl : ts=[] := List.length_eq_zero_iff.mp (by omega);simp [scan]
  | succ B ih =>
    cases ts with
    | nil => simp [scan,step,run_seq,run_ifBlank,ht,input,ih [] s ht (by simp)]
    | cons x ts =>
      let z := run step s
      have fit' : ts.length≤B := by simpa using fit
      cases x with
      | none =>
        have h : z 0=input ts ∧ z 41=s 41 := by simp [z,step,run_ifBlank,run_ifBit,run_seq,run_prim,Prim.apply,ht,input,hd]
        rw [scan,run_seq,ih ts z h.1 fit',h.2];rfl
      | some b =>
        have h : z 0=input ts ∧ z 41=s 41++[b] := by simp [z,step,run_ifBlank,run_ifBit,run_seq,run_prim,Prim.apply,ht,input,hd,moveN]
        rw [scan,run_seq,ih ts z h.1 fit',h.2];simp [List.append_assoc]
theorem laws (xs : List Word) : input (tokens xs)=encodeTuple xs ∧ (tokens xs).filterMap id=xs.flatten := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have block : input (x.map some++[none])=MultiTapeTM.frame x := by
      induction x with
      | nil => rfl
      | cons b x ih => simpa [input,frame_eq,frameBody] using congrArg (fun w => true::b::w) ih
    change input ((x.map some++[none])++tokens xs)=_ ∧ _
    have eq : input ((x.map some++[none])++tokens xs)=input (x.map some++[none])++input (tokens xs) := List.flatMap_append
    rw [eq,block,ih.1,encodeTuple_cons]
    simp [tokens,List.filterMap_append] at ih ⊢
    exact ih.2
theorem flags (n : ℕ) : (scan n).LoopFree ∧ (scan n).CoinFree ∧ (scan n).pcount≤1+12*n := by
  induction n with
  | zero => exact ⟨trivial,rfl,by decide⟩
  | succ n ih =>
    refine ⟨⟨by repeat constructor,ih.1⟩,?_,?_⟩
    · simpa [scan,CoinFree,coinFreeB,step,moveN,nop] using ih.2.1
    · simp only [scan,pcount,Nat.mul_succ];have : step.pcount≤12 := by decide
      omega
theorem law (B : ℕ) (xs : List Word) (fit : (encodeTuple xs).length≤B) :
    (machine B).run (encodeTuple xs)=PMF.pure xs.flatten := by
  have le (ts : List (Option Bool)) : ts.length≤(input ts).length := by
    induction ts with
    | nil => rfl
    | cons x ts ih => cases x <;> simp [input] at * <;> omega
  rw [machine,run_pM _ (flags B).1 (flags B).2.1 _ _ fit,exec B (tokens xs) _ (by simp [inputStore,(laws xs).1])
    ((le _).trans (by simpa [(laws xs).1] using fit)),(laws xs).2]
  rfl
theorem cost (B : ℕ) : (machine B).cost≤KM*(B+(1+12*B)+2)^2 := by
  apply (cost_pM_le _ (flags B).1 _).trans
  have h := (flags B).2.2
  gcongr <;> first | exact h | omega
end Foundations.ThresholdBLSUnframe
