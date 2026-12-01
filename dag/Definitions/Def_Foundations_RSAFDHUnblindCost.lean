import Definitions.Def_Foundations_RSAFDHUnblind
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # Uniform cost of native RSA-FDH unit unblinding in the ROM reduction -/
namespace Foundations.RSAFDHUnblindCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo MerkleBounds RSAHashStages RSAHashWires
variable {ι : Type} {z f g : ι → ℕ}
private theorem routeBound (a : Poly z f) (b : Poly z g) : Poly z (fun i => RSAHashWires.bound (f i) (g i)) := by
  let steps := (((a.add (const 6)).mul b).add (const 1))
  let states := (((const 60).mul steps).add a).add (const 5)
  let L := a.add (const 1)
  exact ((((((const 2).mul L).add (const 2)).add (steps.mul ((((const 2).mul L).add ((const 2).mul steps)).add (const 5)))).add (((const 2).mul (L.add steps)).add (const 2))).add ((((const 6).mul states).mul (const (3^9))).mul ((const 40).add states)))

private theorem gcdBound (a : Poly z f) : Poly z (fun i => BezoutInverseMachine.bound (f i)) := by
  let c := ((const 10).mul a).add (const 20)
  let w := (((const 2).mul a).add (const 1)).add c
  let states := ((((const 60).mul c).add (const RSATDF.InvModP.main.size)).add ((const 2).mul a)).add (const 5)
  exact (((((((const 2).mul (((const 2).mul a).add (const 1))).add (const 2)).add (c.mul (((const 2).mul w).add (const 5)))).add ((const (SigabaNeo.Tape.Prog.tbC RSATDF.InvModP.main)).mul ((w.add (const 1)).pow (SigabaNeo.Tape.Prog.tbD RSATDF.InvModP.main)))).add (((const 2).mul w).add (const 2))).add ((((const 6).mul states).mul (const (3^47))).mul ((const 192).add states)))


theorem uniform : ∃ K d : ℕ,∀ L : ℕ,(RSAFDHUnblind.machine L).cost≤K*(L+1)^d := by
  let z := fun L : ℕ => L
  have w : Poly z (fun i => i) := linear (by intro i;simp [z])
  have wire : Poly z (fun L => (route [L,L,L] RSAFDHUnblind.feed).bound) := by
    apply routeBound
    · simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
      with_reducible repeat' first | exact w | apply const | apply Poly.add | apply Poly.mul
    · simp only [RSAFDHUnblind.feed,tuple,width,List.getElem?_cons_zero,List.getElem?_cons_succ,
        Option.getD_some,List.length_cons,List.length_nil,length_toBits]
      with_reducible repeat' first | exact w | apply const | apply Poly.add | apply Poly.mul
  have inv : Poly z BezoutInverseMachine.bound := gcdBound w
  have core : Poly z (fun L => AccumulatorSignedPower.bound L 1) := by
    unfold AccumulatorSignedPower.bound AccumulatorSignedPower.fullCap Carry.onFirstFactor
    with_reducible repeat' first | exact inv | exact w | apply const | apply Poly.add | apply Poly.mul | apply Poly.pow
  exact (((const 500000).mul wire).mul core).of_le (fun L =>
    (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (route _ _).cost)
      (AccumulatorSignedPower.cost L 1)))
end Foundations.RSAFDHUnblindCost
