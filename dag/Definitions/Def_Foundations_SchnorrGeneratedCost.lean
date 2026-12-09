import Definitions.Def_Foundations_SchnorrGeneratedClient
import Definitions.Def_Foundations_SigmaGeneratedFork
/-! # Resource bound of the Schnorr discrete-log inverter
The polynomial is uniform over groups, attacker descriptions and all clocks.
It includes building the public key headers, generating every conversation,
both executions and the modular extraction routine. -/
namespace Foundations.SchnorrGeneratedCost
open SigabaNeo DLog SigmaProtocol MerkleBounds SchnorrGeneratedViews
structure Job where
  P : ZpParams
  valid : P.Valid
  p : Params
  d : ID.Params
  A : Machine 4
  r : ℕ
  t : ℕ
def size (v : Job) := v.A.cost+v.P.width+v.t+v.p.chalLen+v.p.secBits+v.d.secBits+v.r
noncomputable def args (v : Job) : SigmaGeneratedFork.Instance :=
  ⟨Schnorr.rel v.P,v.p,J v.P v.p v.t,v.d,I v.P v.p v.d v.t,v.r,v.P.width,v.A⟩
theorem uniform : ∃ K d : ℕ,∀ v : Job,(SchnorrGeneratedDL.machine v.r v.P v.p v.d v.t v.A).cost≤K*(size v+1)^d := by
  let z : Job → ℕ := size
  have w : Poly z (fun (v : Job) => v.P.width) := by apply linear;intro v;unfold z size;omega
  have h : Poly z (fun (v : Job) => v.p.chalLen) := by apply linear;intro v;unfold z size;omega
  have l : Poly z (fun (v : Job) => v.p.secBits) := by apply linear;intro v;unfold z size;omega
  have s : Poly z (fun (v : Job) => v.d.secBits) := by apply linear;intro v;unfold z size;omega
  have t : Poly z Job.t := by apply linear;intro v;unfold z size;omega
  have r : Poly z Job.r := by apply linear;intro v;unfold z size;omega
  have a : Poly z (fun (v : Job) => v.A.cost) := by apply linear;intro v;unfold z size;omega
  have id (o : ID.Alg) : Poly z (fun (v : Job) => ((I v.P v.p v.d v.t).machine o).cost) :=
    ((const SchnorrIDM.IDImpl.costCI).mul (((((w.add t).add h).add s).add (const 1)).pow SchnorrIDM.IDImpl.dI)).of_le (fun (v : Job) =>
      (Finset.single_le_sum (f:=fun j => ((I v.P v.p v.d v.t).machine j).cost)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (SchnorrIDM.IDImpl.cost_le (P:=v.P) (p:=v.d) (ℓ:=v.p.chalLen) (t:=v.t) v.valid))
  have sig (o : Alg) : Poly z (fun (v : Job) => ((J v.P v.p v.t).machine o).cost) :=
    ((const SchnorrM.SchnorrImpl.costC).mul (((((w.add t).add l).add h).add (const 1)).pow 4)).of_le (fun (v : Job) =>
      (Finset.single_le_sum (f:=fun j => ((J v.P v.p v.t).machine j).cost)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (SchnorrM.SchnorrImpl.cost_le (P:=v.P) (p:=v.p) (t:=v.t) v.valid))
  have ip : Poly z (fun (v : Job) => (ID.paramsWord v.d).length) := (((const 2).mul s).add (const 1)).of_le
    (by intro v;simp [ID.paramsWord,GGM.length_encodeTuple',unary])
  have sp : Poly z (fun (v : Job) => (paramsWord (Schnorr.rel v.P) v.p).length) :=
    ((((((const 2).mul l).add ((const 2).mul h)).add ((const 12).mul w)).add (const 9))).of_le
      (by intro v;simp [paramsWord,Schnorr.rel,GGM.length_encodeTuple',unary,DLog.bitsLE];omega)
  have base := ((((((((a.add r).add h).add ip).add (id ID.Alg.gen)).add (id ID.Alg.prove1)).add (id ID.Alg.verify1)).add (id ID.Alg.prove2)).add (id ID.Alg.verify2))
  have vt := (id ID.Alg.verify1).of_le (f:=fun (v : Job) => ((I v.P v.p v.d v.t).machine ID.Alg.verify1).time) (fun (v : Job) => Nat.le_add_right ..)
  have sa := ((((((sp.add ip).add w).add h).add (sig Alg.simulate)).add vt).add a)
  have total : Poly z (fun (v : Job) => SigmaGeneratedFork.size (args v)) := (((base.add sp).add (sig Alg.extract)).add sa)
  obtain ⟨K,d,F⟩ := SigmaGeneratedFork.cost
  exact ((const K).mul ((total.add (const 1)).pow d)).of_le (fun i => F (args i))
end Foundations.SchnorrGeneratedCost
