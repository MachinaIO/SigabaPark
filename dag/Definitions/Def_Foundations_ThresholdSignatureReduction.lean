import Definitions.Def_Foundations_ThresholdSignatureBudget

/-! # Concrete uniform reduction from threshold forgery to ordinary signing -/
namespace Foundations.ThresholdSignatureBudget
open SigabaNeo Cslib Turing MRoutine EtMR MerkleBounds GenericThresholdSig
open ThresholdSignaturePorts (Data)
open ThresholdSignatureParameters

private theorem workspace (i : Instance) : let D := data i
    3^(42+mTapes D.Mc) ≤ 3^45*((D.M.cost+D.N.cost)^2) := by
  intro D
  have hM := ElGamalE.three_pow_tapes_le D.M
  have hN := ElGamalE.three_pow_tapes_le D.N
  let k := max D.M.tapes D.N.tapes
  have hp : 3^k≤D.M.cost+D.N.cost := by
    unfold k;rcases le_total D.M.tapes D.N.tapes with h|h
    · rw [Nat.max_eq_right h];omega
    · rw [Nat.max_eq_left h];omega
  change 3^(42+(k+k+1+2))≤_
  rw [show 42+(k+k+1+2)=45+k*2 by omega,pow_add,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)

theorem uniform_cost : P (fun i => ((data i).machine i.A (hostCap i.b i.S)).cost) := by
  have h := bounds
  have port := (const 2000000).mul (control.pow 2)
  have clocks := ((const 4).mul port).of_le (f:=fun i => (data i).clocks) (by
    intro i
    calc
      _ ≤ ∑ _o : Fin 4,2000000*(data i).control^2 := Finset.sum_le_sum (fun o _ => ((data i).controls o).1)
      _ = _ := by simp)
  have states := ((const 1).add ((const 4).mul ((const 9).add (port.add (const 1))))).of_le
    (f:=fun i => ThresholdForwardMachine.states (data i).ports) (by
      intro i
      unfold ThresholdForwardMachine.states
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _o : Fin 4,(9+(2000000*(data i).control^2+1)) := Finset.sum_le_sum (fun o _ => by
          have := ((data i).controls o).2;omega)
        _ = _ := by simp)
  have exp := ((const (3^45)).mul ((machines.1.add machines.2).pow 2)).of_le workspace
  have dim := exp.of_le (f:=fun i => 42+mTapes (data i).Mc) (by intro i;exact (Nat.lt_pow_self (by decide : 1<3)).le)
  have reply := ((((const 6).mul h.B).add (const 3)).add (h.n.mul (((const 2).mul h.B).add (const 1)))).add h.answer
  have total := ((((((((h.a.add h.pw).add h.V).add h.answer).add clocks).add reply).add states).add exp).add dim).add (const 39)
  exact ((const (400*360*3^12*10000+1000000)).mul (total.pow 10)).of_le
    (fun i => ThresholdForwardMachine.cost (data i).ports i.A _ _ _ _ _ (by decide) (by decide))

theorem uniform : ∃ K d : ℕ, ∀ (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig),
    b.msgLens=p.msgLens → ∀ (A : Machine 2) (u : ℕ),u∈Finset.Icc 1 p.n → ∃ R : Machine 1,
    SecurityTrace.Simulates p b S (implementation p b S) (Signature.cost S) A u R ∧
      R.cost≤K*(SecurityTrace.simulationSize p b S+A.cost)^d := by
  obtain ⟨K,d,budget⟩ := uniform_cost
  refine ⟨K*2^d,d,?_⟩
  intro p b S lens A u hu
  have he := Finset.mem_Icc.mp hu
  let j : Fin p.n := ⟨u-1,by omega⟩
  have ju : j.val+1=u := by dsimp [j];omega
  have mem : j.val+1∈IndexScan.indices p.n := by simpa [ju,IndexScan.indices] using hu
  obtain ⟨l,r,order⟩ := List.mem_iff_append.mp mem
  rw [←ju]
  apply ThresholdAuxiliaryKeys.signature_machine p b S A j lens
  intro x hx
  let i : Instance := ⟨p,b,S,A,j,l,r,x,order,hx⟩
  refine ⟨(data i).machine A (hostCap b S),?_,fun z hz => supported_run p b S A j l r x order hx z hz⟩
  have pos : 1≤z i := by unfold z SecurityTrace.simulationSize;omega
  have step : z i+1≤2*z i := by omega
  apply (budget i).trans
  calc
    K*(z i+1)^d ≤ K*(2*z i)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left step _)
    _ = _ := by rw [Nat.mul_pow,Nat.mul_assoc];rfl

end Foundations.ThresholdSignatureBudget
