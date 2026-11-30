import Definitions.Def_Foundations_CramerShoup_RedFieldPath

/-! # Straight-line tape operations for the reduction's query packets

Each instruction leaves the four scratch registers blank. The value semantics
includes every truncation in the emitted program, including on malformed input.
-/
namespace Foundations.CSM.PacketCode
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM
open FieldPath Packed
abbrev Reg := Fin 37
def reg (i : Reg) : Fin 42 := ⟨i.val,by omega⟩

def below (a : Reg) (b : Fin 42) (h : 37 ≤ b.val) : reg a ≠ b := by intro e; have := congrArg Fin.val e; change a.val = b.val at this; omega

def push (n : ℕ) (i : Reg) : Move n :=
  (Move.copy 38 (reg i)).seq <| (Move.takeWord 39 38 (by decide) n le_rfl).seq <|
  (Move.clear 38).seq (Move.write 37 39 (by decide))

def collect (n : ℕ) : List Reg → Move n
  | [] => Move.copy 37 37
  | i::is => (push n i).seq (collect n is)

theorem push_spec (n : ℕ) (i : Reg) (s : Store 42) (h38 : s 38 = []) (h39 : s 39 = []) :
    (push n i).ready s ∧ (push n i).act s =
      Function.update s 37 (s 37 ++ MultiTapeTM.frame ((s (reg i)).take n)) := by
  constructor
  · simp [push,Move.seq,Move.copy,Move.takeWord,Move.clear,Move.write,h39]
  · funext j
    by_cases h7 : j = 37 <;> by_cases h8 : j = 38 <;> by_cases h9 : j = 39 <;>
      simp_all [push,Move.seq,Move.copy,Move.takeWord,Move.clear,Move.write,Function.update_apply]

theorem collect_spec (n : ℕ) (is : List Reg) (s : Store 42) (h38 : s 38 = []) (h39 : s 39 = []) :
    (collect n is).ready s ∧ (collect n is).act s =
      Function.update s 37 (s 37 ++ encodeTuple (is.map fun i => (s (reg i)).take n)) := by
  induction is generalizing s with
  | nil => simp [collect,Move.copy,encodeTuple_nil]
  | cons i is ih =>
    have ⟨hr,ha⟩ := push_spec n i s h38 h39
    simp only [collect,Move.seq,hr,ha,true_and,List.map_cons,encodeTuple_cons]
    have h := ih (Function.update s 37 (s 37 ++ MultiTapeTM.frame ((s (reg i)).take n)))
      (by simp [h38]) (by simp [h39])
    have other (r : Reg) : Function.update s 37 (s 37 ++ MultiTapeTM.frame ((s (reg i)).take n)) (reg r) =
        s (reg r) := Function.update_of_ne (below r 37 (by decide)) ..
    simpa only [Function.update_self,Function.update_idem,other,List.append_assoc] using h

inductive Instr
  | get (o i : Reg) (ds : List Direction)
  | put (o : Reg) (w : List Bool)
  | cat (o a b : Reg)
  | frame (o i : Reg)
  | tuple (o : Reg) (fields : List Reg)
  | select (o a b yes no : Reg)
deriving Inhabited

def target : Instr → Reg
  | .get o .. | .put o .. | .cat o .. | .frame o .. | .select o .. | .tuple o .. => o

def value (n : ℕ) (s : Store 42) : Instr → List Bool
  | .get _ i ds => follow n ds (s (reg i))
  | .put _ w => w.take n
  | .cat _ a b => s (reg a) ++ (s (reg b)).take n
  | .frame _ i => MultiTapeTM.frame ((s (reg i)).take n)
  | .tuple _ js => encodeTuple (js.map fun i => (s (reg i)).take n)
  | .select _ a b yes no => if s (reg a) = s (reg b) then s (reg yes) else s (reg no)

def instruction (n : ℕ) : Instr → Move n
  | .get o i ds => project (reg o) (reg i) (below o _ (by decide)) (below o _ (by decide)) ds
  | .put o w => (Move.clear (reg o)).seq (Move.literal (reg o) (w.take n))
  | .cat o a b => (Move.copy 37 (reg a)).seq <| (Move.copy 38 (reg b)).seq <|
      (Move.takeWord 37 38 (by decide) n le_rfl).seq <| (Move.copy (reg o) 37).seq <|
      (Move.clear 37).seq (Move.clear 38)
  | .frame o i => (Move.copy 37 (reg i)).seq <| (Move.takeWord 38 37 (by decide) n le_rfl).seq <|
      (Move.clear 37).seq <| (Move.write 37 38 (by decide)).seq <| (Move.copy (reg o) 37).seq (Move.clear 37)
  | .tuple o js => (collect n js).seq ((Move.copy (reg o) 37).seq (Move.clear 37))
  | .select o a b yes no => (Move.equal (reg a) (reg b) 39).seq <|
      (Move.choose 39 (Move.copy (reg o) (reg yes)) (Move.copy (reg o) (reg no))).seq (Move.clear 39)

def Clean (s : Store 42) : Prop := ∀ j, 37 ≤ j.val → s j = []

theorem instruction_spec (n : ℕ) (i : Instr) (s : Store 42) (hs : Clean s) :
    (instruction n i).ready s ∧ (instruction n i).act s = Function.update s (reg (target i)) (value n s i) := by
  have b37 (r : Reg) := below r 37 (by decide)
  have b38 (r : Reg) := below r 38 (by decide)
  have b39 (r : Reg) := below r 39 (by decide)
  have s37 := hs 37 (by decide)
  have s38 := hs 38 (by decide)
  have s39 := hs 39 (by decide)
  cases i with
  | get o i ds => exact project_spec (reg o) (reg i) _ _ ds s (hs 40 (by decide)) (hs 41 (by decide))
  | put o w => simp [instruction,Move.seq,Move.clear,Move.literal,target,value]
  | cat o a b =>
    have ho37 := b37 o; have ho38 := b38 o; have h37o := Ne.symm ho37; have h38o := Ne.symm ho38
    constructor
    · simp [instruction,Move.seq,Move.copy,Move.takeWord,Move.clear]
    · funext j
      by_cases ho : j = reg o <;> by_cases h37 : j = 37 <;> by_cases h38 : j = 38 <;>
        simp_all [instruction,Move.seq,Move.copy,Move.takeWord,Move.clear,target,value,Function.update_apply]
  | frame o i =>
    have ho37 := b37 o; have ho38 := b38 o; have h37o := Ne.symm ho37; have h38o := Ne.symm ho38
    constructor
    · simp [instruction,Move.seq,Move.copy,Move.takeWord,Move.clear,Move.write,s38]
    · funext j
      by_cases ho : j = reg o <;> by_cases h37 : j = 37 <;> by_cases h38 : j = 38 <;>
        simp_all [instruction,Move.seq,Move.copy,Move.takeWord,Move.clear,Move.write,target,value,Function.update_apply]
  | tuple o js =>
    obtain ⟨hr,ha⟩ := collect_spec n js s s38 s39
    have ho := b37 o; have h37o := Ne.symm ho
    constructor
    · simp [instruction,Move.seq,Move.copy,Move.clear,hr]
    · funext j
      by_cases h : j = reg o <;> by_cases hj : j = 37 <;>
        simp_all [instruction,Move.seq,Move.copy,Move.clear,target,value,Function.update_apply]
  | select o a b yes no =>
    have ho39 := b39 o; have h39o := Ne.symm ho39
    by_cases e : s (reg a) = s (reg b) <;> constructor
    all_goals try solve | simp [instruction,Move.seq,Move.equal,Move.choose,Move.copy,Move.clear,e,hd_cons]
    all_goals
      funext j
      by_cases ho : j = reg o <;> by_cases h39 : j = 39 <;>
        simp_all [instruction,Move.seq,Move.equal,Move.choose,Move.copy,Move.clear,target,value,Function.update_apply,hd_cons]

def program (n : ℕ) : List Instr → Move n
  | [] => Move.copy 1 1
  | i::is => (instruction n i).seq (program n is)

def eval (n : ℕ) : List Instr → Store 42 → Store 42
  | [],s => s
  | i::is,s => eval n is (Function.update s (reg (target i)) (value n s i))

theorem program_spec (n : ℕ) (is : List Instr) (s : Store 42) (hs : Clean s) :
    (program n is).ready s ∧ (program n is).act s = eval n is s := by
  induction is generalizing s with
  | nil => simp [program,Move.copy,eval]
  | cons i is ih =>
    have h := instruction_spec n i s hs
    have hn : Clean (Function.update s (reg (target i)) (value n s i)) :=
      fun j hj => (Function.update_of_ne (Ne.symm (below _ j hj)) ..).trans (hs j hj)
    simpa only [program,Move.seq,eval,h.1,h.2,true_and] using ih _ hn

noncomputable def machine (C : CramerShoup.Comp) (is : List Instr) := wide C (program (nn C) is)

theorem run (C : CramerShoup.Comp) (is : List Instr) (x : List Bool) (hx : x.length ≤ 4*nn C+4) :
    (machine C is).run x = PMF.pure (eval (nn C) is (inputStore 0 x) 1) := by
  have h := program_spec (nn C) is (inputStore 0 x) (fun j hj => by simp [inputStore,Function.update_of_ne (show j ≠ 0 by rintro rfl; simp at hj)])
  rw [machine,wide_run _ _ _ hx h.1,h.2]

end Foundations.CSM.PacketCode
