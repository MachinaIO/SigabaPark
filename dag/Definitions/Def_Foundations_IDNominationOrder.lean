import Definitions.Def_Foundations_IDChronologicalNomination
/-! # The exact ordering and empty-field conventions of native nomination
The winning row is selected in verifier-slot order. Identical challenge
pairs in several log positions nominate their earliest occurrence. -/
namespace Foundations.IDNominationOrder
open SigabaNeo Cslib IDHostCircuit IDNominationScan IDChronologicalNomination SigabaNeo.Tape.Prog
def winning (w : W) := decide (nth 3 w≠[])
def hit (b : Bool) (key : W) (p : W) (w : W) :=
  if b then if w=key then encodeTuple [p] else [] else if winning w then w else []
def first (b : Bool) (key pos : W) : List W → W
  | [] => []
  | w::ws => let out := hit b key pos w
             if out=[] then first b key (pos++[true]) ws else out
private theorem finish (b : Bool) (r : ℕ) (rows : List W) (n key pos : W) (fit : rows.length≤r) :
    ((step b)^[r] ⟨encodeTuple rows,n,key,pos⟩).hit =
      if n=[] then first b key pos rows else n := by
  induction r generalizing rows n pos with
  | zero => obtain rfl : rows=[] := List.length_eq_zero_iff.mp (by omega);simp [first]
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    cases rows with
    | nil =>
      have st : step b ⟨encodeTuple [],n,key,pos⟩=⟨encodeTuple [],n,key,pos++[true]⟩ := by
        simp [step,nth,Turing.MultiTapeTM.dropFrame,Turing.MultiTapeTM.unframe,encodeTuple_nil]
      rw [st,ih [] n _ (by simp)];rfl
    | cons w ws =>
      have nz : encodeTuple (w::ws)≠[] := by simp [encodeTuple_cons,Turing.MultiTapeTM.frame]
      have st : step b ⟨encodeTuple (w::ws),n,key,pos⟩=
          ⟨encodeTuple ws,if n=[] then hit b key pos w else n,key,pos++[true]⟩ := by
        simp [step,nth_tuple,IDResumeRegisters.tailStream,←IDResumeRegisters.tailStream,hit,winning,nz,List.getD,
          show Turing.MultiTapeTM.dropFrame (encodeTuple (w::ws))=encodeTuple ws from IDResumeRegisters.tailStream (w::ws)]
      rw [st,ih ws _ _ (by simpa using fit)]
      by_cases hn : n=[] <;> simp [hn,first]
theorem order (b : Bool) (key : W) (r : ℕ) (rows : List W) (fit : rows.length≤r) :
    result b (encodeTuple rows) key r=first b key [] rows := by
  simpa [result,start] using finish b r rows [] key [] fit
theorem slot (key pos : W) (rows : List W) :
    first false key pos rows=(rows.find? winning).getD [] := by
  induction rows generalizing pos with
  | nil => rfl
  | cons w ws ih =>
    by_cases yes : winning w
    · have nonempty : w≠[] := by rintro rfl;simp [winning,nth,Turing.MultiTapeTM.unframe,Turing.MultiTapeTM.dropFrame] at yes
      simp [first,hit,yes,nonempty,List.find?_cons]
    · simp [first,hit,yes,List.find?_cons,ih]
theorem index (key : W) (j : ℕ) (rows : List W) :
    first true key (unary j) rows =
      if key∈rows then encodeTuple [unary (j+rows.idxOf key)] else [] := by
  induction rows generalizing j with
  | nil => simp [first]
  | cons w ws ih =>
    by_cases yes : w=key
    · subst w;simp [first,hit,encodeTuple_cons,Turing.MultiTapeTM.frame,List.idxOf_cons_self]
    · have u : unary j++[true]=unary (j+1) := by simp [unary,List.replicate_succ']
      simp [first,hit,yes,Ne.symm yes,ih,u,List.idxOf_cons_ne,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
end Foundations.IDNominationOrder
