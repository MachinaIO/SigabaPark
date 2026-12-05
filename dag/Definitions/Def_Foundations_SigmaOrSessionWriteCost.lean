import Definitions.Def_Foundations_SigmaOrSessionWrite
import Definitions.Def_Foundations_GQCost

namespace Foundations.SigmaOrSessionWriteCost
open SigabaNeo SigmaOrSessionWrite GQCost GQTape MerkleBounds ShamirRoot RSAHashWires RSAHashStages SigmaShares
structure Args where
  M : Machine
  rq : ℕ
  left : ℕ
  right : ℕ
  t : ℕ
  s : ℕ
def size (i : Args) := i.M.cost+i.rq+i.left+i.right+i.t+i.s
theorem uniform : ∃ K d : ℕ,∀ i : Args,
    (opening i.M i.rq i.left i.right i.t i.s).M.cost+(closing i.M i.rq i.left i.right i.t).M.cost≤K*(size i+1)^d := by
  have m : Poly size (fun i => i.M.cost) := linear (by intro i;unfold size;omega)
  have rq : Poly size Args.rq := linear (by intro i;unfold size;omega)
  have l : Poly size Args.left := linear (by intro i;unfold size;omega)
  have r : Poly size Args.right := linear (by intro i;unfold size;omega)
  have t : Poly size Args.t := linear (by intro i;unfold size;omega)
  have s : Poly size Args.s := linear (by intro i;unfold size;omega)
  have o : Poly size (fun i => (opening i.M i.rq i.left i.right i.t i.s).bound) := by
    apply sqStage
    · apply sv
      case ha => exact m
      all_goals simp only [width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,Option.getD_some]
      all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
    · apply rt
      all_goals simp only [openExpr,limbs2,firstField,secondField,tuple,width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
      all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have c : Poly size (fun i => (closing i.M i.rq i.left i.right i.t).bound) := by
    apply sqStage
    · apply sv
      case ha => exact m
      all_goals simp only [width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,Option.getD_some]
      all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
    · apply rt
      all_goals simp only [closeExpr,tuple,width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
      all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  exact (o.add c).of_le (fun _ => Nat.add_le_add (Stage.cost _) (Stage.cost _))
end Foundations.SigmaOrSessionWriteCost
