import Definitions.Def_Foundations_CramerShoup_RedPacketKit

/-! # Compositional instruction weights for packed-state programs -/
namespace Foundations.CSM.PacketWeight
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode FieldPath

def pathCost : List Direction → ℕ
  | [] => 1
  | .head::ds => 10 + pathCost ds
  | .tail::ds => 9 + pathCost ds

def cost : Instr → ℕ
  | .get _ _ ds => 1 + pathCost ds
  | .put _ _ => 2
  | .cat _ _ _ => 7
  | .frame _ _ => 11
  | .tuple _ js => 9*js.length+3
  | .select _ _ _ _ _ => 5

def total : List Instr → ℕ
  | [] => 1
  | i::is => cost i + total is

theorem walk_cost (n : ℕ) (o : Fin 42) (a : o ≠ 40) (b : o ≠ 41) (ds : List Direction) :
    (walk (n := n) o a b ds).block.weight = pathCost ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases d <;> change _ + (walk (n := n) o a b ds).block.weight = _ <;> rw [ih] <;> rfl

theorem collect_cost (n : ℕ) (js : List Reg) : (collect n js).block.weight = 9*js.length+1 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change 9+(collect n js).block.weight = 9*(js.length+1)+1
    rw [ih]; omega

theorem instruction_cost (n : ℕ) (i : Instr) : (instruction n i).block.weight = cost i := by
  cases i with
  | get o j ds => exact congrArg (1+·) (walk_cost n _ _ _ ds)
  | tuple o js =>
    change (collect n js).block.weight+2 = _
    rw [collect_cost]; rfl
  | _ => rfl

theorem program_cost (n : ℕ) (is : List Instr) : (program n is).block.weight = total is := by
  induction is with
  | nil => rfl
  | cons i is ih => exact congrArg₂ (·+·) (instruction_cost n i) ih

macro "packet_budget" : tactic => `(tactic|
  (rw [program_cost]; simp only [total,cost,fieldAt,copy,field,dropFields,List.replicate_succ,
    List.replicate_zero,List.nil_append,List.cons_append,pathCost,List.length_cons,List.length_nil]; decide))

end Foundations.CSM.PacketWeight
