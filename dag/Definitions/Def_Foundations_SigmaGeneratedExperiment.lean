import Definitions.Def_Foundations_SigmaGeneratedFork
import Definitions.Def_Foundations_IDOneWayExperiment
/-! # Repeated identification in the standard one-way key generation game
The same generated keys are used for impersonation and inversion. The public
parameters and key are delivered according to Attack Game 19.2. -/
namespace Foundations.SigmaGeneratedExperiment
open SigabaNeo Cslib SigmaProtocol IDHostCircuit SigmaGeneratedFork
noncomputable def inputSize (i : Instance) (o : OneWayKeyGen.Params) :=
  size i+(OneWayKeyGen.paramsWord i.R o).length+(i.I.machine ID.Alg.gen).time
private theorem price (a b C e : ℕ) (h : b≤C*(a+1)^e) (w n : ℕ) :
    w+n+b+1≤(C+3)*(a+w+n+1)^(e+1) := by
  let z := a+w+n+1
  have hz : 1≤z := by unfold z;omega
  have base : a+1≤z := by unfold z;omega
  have seed : w+n+1≤z := by unfold z;omega
  have pow : z≤z^(e+1) := by calc
    _ = z^1 := by simp
    _ ≤ _ := Nat.pow_le_pow_right hz (by omega)
  have h' := (h.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left base e))).trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hz (show e≤e+1 by omega)))
  change _≤(C+3)*z^(e+1)
  rw [Nat.add_mul];nlinarith [seed.trans pow]
theorem reduction : ∃ K d : ℕ,∀ (i : Instance) (o : OneWayKeyGen.Params) (x : W → i.R.X) (y : W → i.R.Y) (keep : W → W → W),
    SpecialSound i.R i.p i.J → SpecialHVZK i.R i.p i.J →
    (∀ a∈(ID.gen i.d i.I).support,i.R.rel (x a.2) (y a.1) ∧ a.1.length=i.Y ∧ i.R.encY (y a.1)=a.1) →
    (∀ a∈(ID.gen i.d i.I).support,IDTranscript.transcript i.d i.I a.1 a.2=
      (convLaw i.p i.J (x a.2) (y a.1)).map (fun z => encodeTuple [z.1,z.2.1,z.2.2])) →
    (∀ a∈(ID.gen i.d i.I).support,IDDirectBridge.Laws i.d i.I i.p.chalLen a.1 (keep a.1) (Accepting i.p i.J (y a.1))) →
    ∃ B : Machine,B.cost≤K*(inputSize i o+1)^d ∧
      let ε := ((IDRepeatedHost.real i.r i.d i.I i.A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome) true).toReal
      ε^2/i.r-ε/2^i.p.chalLen≤prob (OneWayKeyGen.owExp i.R o (IDOneWayExperiment.generator i.d i.I) B) (fun a => OneWayKeyGen.InR i.R a.1 a.2) := by
  obtain ⟨C,e,F⟩ := SigmaGeneratedFork.reduction
  obtain ⟨K,d,G⟩ := IDOneWayExperiment.uniform
  refine ⟨K*(C+3)^d,(e+1)*d,?_⟩
  intro i o x y keep ss hz keys views laws
  obtain ⟨B,hB,win⟩ := F i x y keep ss hz keys views laws
  let w := OneWayKeyGen.paramsWord i.R o
  let n := (i.I.machine ID.Alg.gen).time
  refine ⟨IDOneWayExperiment.wrap w n B,?_,?_⟩
  · have p := price (size i) B.cost C e hB w.length n
    calc
      _ ≤ K*(w.length+n+B.cost+1)^d := G w n B
      _ ≤ K*((C+3)*(inputSize i o+1)^(e+1))^d := Nat.mul_le_mul_left K (Nat.pow_le_pow_left p d)
      _ = _ := by rw [mul_pow,←pow_mul];ring
  · exact win.trans_eq (IDOneWayExperiment.advantage i.R o i.d i.I B y (fun k hk => (keys k hk).2.2)).symm
end Foundations.SigmaGeneratedExperiment
