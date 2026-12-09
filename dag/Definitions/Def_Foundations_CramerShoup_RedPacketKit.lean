import Definitions.Def_Foundations_CramerShoup_RedPacketCode

/-! # Packet construction macros and uniform machine costs -/
namespace Foundations.CSM.PacketCode
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open FieldPath Packed
abbrev Word := List Bool

/-- Tuple fields are sampled before the destination changes. -/
def tuple (out : Reg) (fields : List Reg) : List Instr :=
  [.tuple out fields]

def fieldAt (out src : Reg) (i : ℕ) := Instr.get out src (field i)
def copy (out src : Reg) := Instr.get out src []

theorem general_cost (C : CramerShoup.Comp) (t W : ℕ) (m : Move (nn C)) (hm : m.block.weight ≤ W) :
    (wide C m).cost ≤ (KMX*(W+1)^4)*X C t^4 := by
  let Y := (W+1)*X C t
  have hx := one_le_X C t
  have hxy : X C t ≤ Y := by dsimp [Y]; nlinarith
  have hn := nn_le C t
  have hc : m.block.weight*(nn C+1) ≤ 10000000*Y := by
    have h := Nat.mul_le_mul hm (show nn C+1 ≤ 32769*X C t by omega)
    dsimp [Y]; nlinarith
  apply (machCostX m.block.shape (by decide) _ Y (by omega) (by omega) hc (by omega)).trans_eq
  simp only [Y,mul_pow,Nat.mul_assoc]

theorem boundedCode (F : CramerShoup.Comp → List Instr) (W : ℕ)
    (h : ∀ C, (program (nn C) (F C)).block.weight ≤ W) :
    Bounded (fun C _ => machine C (F C)) := ⟨KMX*(W+1)^4,4,fun C t => general_cost C t W _ (h C)⟩

theorem follow_field (n : ℕ) (xs : List Word) (i : ℕ)
    (hs : ∀ x ∈ xs, x.length < n) (hi : i < xs.length) :
    follow n (field i) (encodeTuple xs) = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [field,encodeTuple_cons,head_frame _ _ (hs x (by simp))]
    | succ j =>
      have h : j < xs.length := by simp at hi; omega
      simp only [field,List.replicate_succ,List.cons_append,encodeTuple_cons,tail_frame _ _ _ (hs x (by simp))]
      exact ih j (fun y hy => hs y (List.mem_cons_of_mem _ hy)) h

theorem follow_drop (n : ℕ) (xs : List Word) (suffix : Word) (hs : ∀ x ∈ xs, x.length < n) :
    follow n (dropFields xs.length) (encodeTuple xs ++ suffix) = suffix := by
  induction xs with
  | nil => simp [dropFields,follow,encodeTuple_nil]
  | cons x xs ih =>
    simp only [List.length_cons,dropFields,List.replicate_succ,encodeTuple_cons,List.append_assoc,
      tail_frame _ _ _ (hs x (by simp))]
    exact ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))

/-- Width reduction for fixed routing programs, without evaluating their clocked machines. -/
macro "packet_weight" : tactic => `(tactic|
  simp (config := {maxSteps := 150000}) only [program,instruction,FieldPath.project,FieldPath.walk,
    collect,push,FieldPath.step,FieldPath.field,FieldPath.dropFields,tuple,fieldAt,copy,Move.seq,Move.copy,Move.clear,
    Move.literal,Move.softRead,Move.takeWord,Move.write,Move.equal,Move.choose,Route.seq,Route.copy,
    Route.clear,Route.literal,Route.read,Route.write,List.replicate_succ,List.replicate_zero,List.flatMap_cons,List.flatMap_nil,List.cons_append,
    List.nil_append] <;> decide)

end Foundations.CSM.PacketCode
