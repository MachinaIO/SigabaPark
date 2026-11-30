import Definitions.Def_Foundations_SigmaOrClosedPublic

/-! A common polynomial for parsing, both verifier calls, XOR and rejection. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Foundations.SigmaOrClosedPublic
open SigabaNeo Cslib SigmaAndABI SigmaAndClosedCost GQCost MerkleBounds
open GQTape ShamirRoot SigmaShares RSAHashStages RSAHashWires

local macro "width_cost" : tactic => `(tactic|
  (have aa := Aheader; have ab := Astatement; have ac := Acommit; have ad := Aresponse
   have ba := Bheader; have bb := Bstatement; have bc := Bcommit; have bd := Bresponse
   have h := hLen;have p := pLen
   simp only [abis,locals,inputs,parts,sizes,limbs2,bytes,width,tuple,firstField,secondField,List.nil_append,List.cons_append,
     List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
   with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul))

theorem core_cost : SigmaAndClosedCost.P (fun i => (verifyCore i.A i.B i.p i.h).M.cost) := by
  have l : SigmaAndClosedCost.P (fun i => (component i.A i.h).M.cost) := by
    apply join _ (Acost SigmaProtocol.Alg.verify)
    apply Poly.of_le _ (fun _ => Stage.cost _)
    apply rt <;> width_cost
  have r : SigmaAndClosedCost.P (fun i => (component i.B i.h).M.cost) := by
    apply join _ (Bcost SigmaProtocol.Alg.verify)
    apply Poly.of_le _ (fun _ => Stage.cost _)
    apply rt <;> width_cost
  let q (i : Input) : SigmaSharesCost.Inputs := ⟨bytes (locals i.A),bytes (locals i.B),i.h,
    0,0,0,0,(component i.A i.h).M,(component i.B i.h).M⟩
  have z : SigmaAndClosedCost.P (fun i => SigmaSharesCost.size (q i)) := by
    simp only [SigmaSharesCost.size,q]
    width_cost
  obtain ⟨C,d,h⟩ := SigmaSharesCost.uniform
  apply join
  · apply Poly.of_le _ (fun _ => Stage.cost _)
    apply rt <;> width_cost
  · apply ((MerkleBounds.const C).mul ((z.add (MerkleBounds.const 1)).pow d)).of_le
    intro i
    exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (h (q i))

theorem uniform : ∃ C d : ℕ,∀ (A B : Interface) (pw : W) (h : ℕ),
    (verifier A B pw h).cost ≤ C*(SigmaAndClosedCost.size (SigmaAndClosedPacket.input A B pw h)+1)^d := by
  have sz (A B : Interface) (pw : W) (h : ℕ) :
      (schema A B pw h).length ≤ 32*(SigmaAndClosedCost.size (SigmaAndClosedPacket.input A B pw h)+1) := by
    simp only [schema,SigmaPacket.layout,List.length_append,LamportCanonU.frame_length,List.length_map,
      SigmaAndClosedPacket.pat,SigmaAndClosedPacket.wildPat,List.length_replicate,List.length_nil]
    unfold SigmaAndClosedCost.size SigmaAndClosedPacket.input localSize;dsimp only;omega
  obtain ⟨C,d,cost⟩ := SigmaClosedGuard.uniform
  have idP : SigmaAndClosedCost.P SigmaAndClosedCost.size := linear (fun _ => Nat.le_succ _)
  have z := (MerkleBounds.const 32).mul (idP.add (MerkleBounds.const 1))
  obtain ⟨L,e,b⟩ := (MerkleBounds.const C).mul (((z.add core_cost).add (MerkleBounds.const 1)).pow d)
  refine ⟨L,e,fun A B pw h => ?_⟩
  apply (cost _ _).trans
  apply le_trans _ (b (SigmaAndClosedPacket.input A B pw h))
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right (sz A B pw h) _) 1) _)
end Foundations.SigmaOrClosedPublic
