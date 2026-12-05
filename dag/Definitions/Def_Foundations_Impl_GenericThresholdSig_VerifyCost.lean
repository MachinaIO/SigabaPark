import Definitions.Def_Foundations_Impl_GenericThresholdSig_Verifier

/-! # Uniform cost of checking an untrusted threshold signature -/
namespace Foundations.GenericThresholdSig.VerifyTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM GlueP MerkleBounds ElGamalM

private abbrev ck := KM + 6*3^42*65*241
theorem route_cost (N n t b : ℕ) : (routeM N n t b).cost ≤ ck *
    (N+(1000*(n+1)^2+1000*(t+1)*(N+b+1)+1000*(H N t b+1))+2)^2 := by
  apply (cost_boundedM_le _ (shape ..).1 _).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have h := count_route N n t b; omega) 2)

theorem end_cost (T : ℕ) : (endM T).cost ≤ ck*(100*(T+1))^2 := by
  apply (cost_boundedM_le _ (end_shape ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [endP,decision,pcount,pcount_rdN,pcount_putW,GGM.length_encodeTuple']; omega

theorem det_verifier (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) :
    (verifier p b S).Deterministic := by
  apply Carry.deterministic_andThenLin _ _ (deterministic_boundedM _ (shape ..).2 _)
  apply Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst _ (CombineTape.det_machine p b S) _)
  exact deterministic_boundedM _ (end_shape ..).2 _

theorem cost_uniform : ∃ K d : ℕ, ∀ (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig),
    (verifier p b S).cost ≤ K*(CombineTape.scale p b S)^d := by
  let I := ThresholdSig.Params × Signature.Params × Impl Signature.sig
  let z := fun i : I => i.1.n+(ThresholdSig.paramsWord i.1).length+(Signature.paramsWord i.2.1).length+Signature.cost i.2.2
  have Z : Poly z (fun i : I => CombineTape.scale i.1 i.2.1 i.2.2) := linear (fun _ => le_rfl)
  have n : Poly z (fun i : I => i.1.n) := linear (by intro; dsimp [z]; omega)
  have t := n.of_le (fun i => i.1.t_le)
  have b : Poly z (fun i : I => Signature.cost i.2.2) := linear (by intro; dsimp [z]; omega)
  have N : Poly z (fun i : I => maxInput i.1 i.2.1 i.2.2) := ((const 3).mul ((const 100).mul (Z.pow 2))).add (const 15)
  have h := (N.add (t.mul (((const 2).mul b).add (const 1)))).add (const 1)
  have j := ((((const 1000).mul ((n.add (const 1)).pow 2)).add (((const 1000).mul (t.add (const 1))).mul ((N.add b).add (const 1)))).add ((const 1000).mul (h.add (const 1))))
  have r := ((const ck).mul (((N.add j).add (const 2)).pow 2)).of_le
    (fun i => route_cost (maxInput i.1 i.2.1 i.2.2) i.1.n i.1.t (Signature.cost i.2.2))
  obtain ⟨A,D,f⟩ := CombineTape.cost_uniform
  let C := fun i : I => CombineTape.machine i.1 i.2.1 i.2.2
  have c : Poly z (fun i => (C i).cost) := ⟨A,D,fun i => f i.1 i.2.1 i.2.2⟩
  have ct := c.of_le (fun i => MLoop.time_le_cost (C i))
  have l := (const 100).mul (h.add (const 1))
  have v := ((((const 4).mul l).add (const 15921400)).mul c).of_le
    (fun i => Carry.cost_onFirst_le (C i) (maxPacket (maxInput i.1 i.2.1 i.2.2) i.1.t (Signature.cost i.2.2)))
  have e := ((const ck).mul (((const 100).mul (ct.add (const 1))).pow 2)).of_le (fun i => end_cost (C i).time)
  obtain ⟨K,d,g⟩ := KeyGenTape.seqCost r (KeyGenTape.seqCost v e)
  exact ⟨K,d,fun p b S => g (p,b,S)⟩

end Foundations.GenericThresholdSig.VerifyTape
