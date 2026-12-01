import Definitions.Def_Foundations_FSRecordRecovery

/-! # Uniform tape cost of a successful signed ElGamal record continuation
The concrete Schnorr extractor cost is bounded by its committed uniform
clock and description certificate. Public argument routing and signed
modular exponentiation have polynomial cost in the same public parameters. -/
namespace Foundations.FSRecordBudget
open SigabaNeo DLog SigmaProtocol FSRecordUnmask GQTape ShamirRoot RSAHashWires RSAHashStages
open SigabaNeo.Lattices.Algo MerkleBounds SchnorrM.SchnorrImpl
structure Args where
  P : ZpParams
  valid : P.Valid
  params : SigmaProtocol.Params
  coins : ℕ
  cap : ℕ
def size (i : Args) := i.P.width+i.coins+i.params.secBits+i.params.chalLen+i.cap
private theorem price : Poly size (fun i => (machine i.P i.params i.coins i.cap).cost) := by
  let H := Poly size
  have w : H (fun i => i.P.width) := linear (fun i => by unfold size;omega)
  have e := w.of_le (fun i => Sw_le i.valid)
  have c : H Args.cap := linear (fun i => by unfold size;omega)
  have sim : H (fun i => ((impl i.P i.params i.coins).machine Alg.extract).cost) := by
    apply ((MerkleBounds.const costC).mul ((linear (fun i => show i.P.width+i.coins+i.params.secBits+i.params.chalLen+1≤size i+1 by unfold size;omega)).pow 4)).of_le
    intro i
    exact (Finset.single_le_sum (f:=fun a => ((impl i.P i.params i.coins).machine a).cost)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ Alg.extract)).trans (cost_le i.params i.coins i.valid)
  have ar : H (fun i => (arithmetic i.P).bound) := by
    unfold arithmetic
    apply GQCost.sqStage (GQCost.rt _ _ ?_ ?_) ?_
    · simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
    · simp only [args,tuple,width,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits,List.length_cons,List.length_nil]
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
    · unfold signed AccumulatorSignedPower.bound AccumulatorSignedPower.fullCap Carry.onFirstFactor BezoutInverseMachine.bound
        BezoutInverseMachine.states BezoutInverseMachine.width BezoutInverseMachine.count
      dsimp only
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have carry := ((((MerkleBounds.const 4).mul c).add (MerkleBounds.const 15921400)).mul sim).of_le (fun i => Carry.cost_onFirst_le _ i.cap)
  exact (((MerkleBounds.const 500000).mul carry).mul (ar.of_le (fun i => (arithmetic i.P).cost))).of_le
    (fun i => Machine.cost_andThenLin_le_mul ..)
theorem uniform : ∃ C d : ℕ,∀ (P : ZpParams) (p : SigmaProtocol.Params) (coins B : ℕ), P.Valid →
    (machine P p coins B).cost≤C*(P.width+coins+p.secBits+p.chalLen+B+1)^d := by
  obtain ⟨C,d,H⟩ := price
  exact ⟨C,d,fun P p coins B hv => H ⟨P,hv,p,coins,B⟩⟩
end Foundations.FSRecordBudget
