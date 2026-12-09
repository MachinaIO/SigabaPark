import Definitions.Def_Foundations_HomScalarProtocol
import Definitions.Def_Foundations_HomSigmaCost
/-! # Uniform cost of the complete homomorphism compiler
The charged inputs include the bit length of the public group order, the packet
widths, and the six supplied group, membership and sampling machines. -/
namespace Foundations.HomScalarCost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib HomScalarExtraction HomScalarMachine
open RSAHashStages RSAHashWires ShamirRoot GQCost MerkleBounds HomSigmaTape
structure Args where
  ops : Ops
  m : ℕ
  header : ℕ
def size (i : Args) :=
  i.header+i.m.size+i.ops.group+i.ops.target+i.ops.challenge+i.ops.identity.length+i.ops.sample.cost+i.ops.hom.cost+i.ops.actG.cost+i.ops.actH.cost+i.ops.divide.cost+i.ops.member.cost
abbrev B := Poly size
private theorem h : B (fun i => i.ops.challenge) := linear (fun i => by unfold size;omega)
private theorem m : B (fun i => i.m.size) := linear (fun i => by unfold size;omega)
private theorem orderB : B (fun i => (HomScalarMachine.sort i.ops.challenge).bound) := by
  unfold HomScalarMachine.sort
  apply sqStage (sv _ _ _ ?_ ?_ (GQExtractCost.df true h))
    (GQExtractCost.branchP ?_ (rt _ _ ?_ ?_) (rt _ _ ?_ ?_))
  all_goals simp only [bytes,width,tuple,pairArg,if_true,if_false,Bool.false_eq_true,List.length_nil,List.length_cons,List.sum_nil,List.sum_cons,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  all_goals with_reducible repeat' first | exact h | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
private theorem programB : B (fun i => (program i.ops.challenge i.m).bound) := by
  unfold program
  apply sqStage orderB (sqStage (sv _ _ _ ?_ ?_ (GQExtractCost.df false h))
    (sqStage (sv _ _ _ ?_ ?_ (GQExtractCost.inv (h.add m))) (rt _ _ ?_ ?_)))
  all_goals simp only [invArg,bytes,width,tuple,List.length_replicate,length_toBits,List.length_nil,List.length_cons,List.sum_nil,List.sum_cons,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  all_goals with_reducible repeat' first | exact h | exact m | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
private theorem scalarB : B (fun i => (scalarStage i.ops.challenge i.m).M.cost) := by
  have small : B (fun i => (ShamirRoot.seq (HomScalarMachine.sort i.ops.challenge)
    (route [1,i.ops.challenge,i.ops.challenge] (tuple [.reg 0,.literal (toBits (i.ops.challenge+i.m.size) 0)]))).bound) := by
    apply sqStage orderB (rt _ _ ?_ ?_)
    all_goals simp only [bytes,width,tuple,length_toBits,List.length_nil,List.length_cons,List.sum_nil,List.sum_cons,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | exact h | exact m | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  apply (small.add programB).of_le
  intro i;unfold scalarStage;split
  · exact (Stage.cost _).trans (Nat.le_add_right ..)
  · exact (Stage.cost _).trans (Nat.le_add_left ..)
theorem uniform : ∃ C d : ℕ,∀ i : Args,
    SigmaProtocol.cost (implementation (kit i.ops i.m) i.header)≤C*(size i+1)^d := by
  obtain ⟨C,d,b⟩ := HomSigmaCost.uniform
  have total : B (fun i => HomSigmaCost.sz (kit i.ops i.m,i.header)) := by
    have lin : B size := linear (fun _ => Nat.le_succ _)
    apply ((lin.add h).add scalarB).of_le
    intro i
    simp only [HomSigmaCost.sz,kit,size];omega
  exact ((MerkleBounds.const C).mul ((total.add (MerkleBounds.const 1)).pow d)).of_le (fun i => b ..)
end Foundations.HomScalarCost
