import Definitions.Def_Foundations_Impl_GenericThresholdSig_Combine

/-! # Determinism and uniform polynomial cost of threshold combination -/
namespace Foundations.GenericThresholdSig.CombineTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP MerkleBounds

private abbrev ck := KM + 6*3^42*65*241

theorem det_prep (b : Signature.Params) (B n t : ℕ) : (JobTape.prepM b B n t).Deterministic := by
  apply Kit.deterministic_machineC
  change (parseP JobTape.ins _ (B+1)).CoinFree
  exact SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..) (JobTape.prep_shape ..).2

theorem det_checker (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) (B : ℕ) :
    (checker p b S B).Deterministic := by
  apply Carry.deterministic_andThenLin _ _ (det_prep b B p.n p.t)
  apply MLoop.deterministic_loopMachine _ _ _ (BlameTape.det_check S (limit B p.t))
  · exact deterministic_boundedM _ (MapTape.shape ..).2 _
  · exact deterministic_boundedM _ (BlameTape.concat_shape ..).2 _

theorem det_machine (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) :
    (machine p b S).Deterministic := by
  apply Carry.deterministic_andThenLin _ _ (deterministic_boundedM _ (pre_shape ..).2 _)
  apply Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst _ (det_checker p b S (cap p b S)) _)
  exact deterministic_boundedM _ (post_shape ..).2 _

theorem prep_cost (b : Signature.Params) (B n t : ℕ) :
    (JobTape.prepM b B n t).cost ≤ KM * (2000*(t+1)*(n+1)*(B+1)+(Signature.paramsWord b).length)^2 := by
  apply (cost_parseM_le _ (JobTape.prep_shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h := JobTape.rows_count B n t
  have g := EtMR.pcount_keepP JobTape.regs
  simp [JobTape.ins,JobTape.prepP,pcount,pcount_putW]
  nlinarith

theorem pre_cost (B : ℕ) : (pre B).cost ≤ ck*(200*(B+1))^2 := by
  apply (cost_boundedM_le _ (pre_shape ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [preP,pcount,pcount_rdL,pcount_frmL,pcount_putW]; omega

theorem post_cost (L N : ℕ) : (post L N).cost ≤ ck*(N+40*(L+1))^2 := by
  apply (cost_boundedM_le _ (post_shape ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [postP,pcount,pcount_rdN,pcount_putW,pcount_mvL,pcount_frmN]; omega

theorem cost_uniform : ∃ K d : ℕ, ∀ (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig),
    (machine p b S).cost ≤ K*(scale p b S)^d := by
  let I := ThresholdSig.Params × Signature.Params × Impl Signature.sig
  let z := fun i : I => i.1.n + (ThresholdSig.paramsWord i.1).length + (Signature.paramsWord i.2.1).length + Signature.cost i.2.2
  have Z : Poly z (fun i : I => scale i.1 i.2.1 i.2.2) := linear (fun _ => le_rfl)
  have n : Poly z (fun i : I => i.1.n) := linear (by intro; dsimp [z]; omega)
  have t := n.of_le (fun i => i.1.t_le)
  have pw : Poly z (fun i : I => (Signature.paramsWord i.2.1).length) := linear (by intro; dsimp [z]; omega)
  have s : Poly z (fun i : I => Signature.cost i.2.2) := linear (by intro; dsimp [z]; omega)
  have B : Poly z (fun i : I => cap i.1 i.2.1 i.2.2) := (const 100).mul (Z.pow 2)
  have l := (t.mul (((const 40).mul B).add (const 32))).add (const 1)
  have a := ((const KM).mul ((((((const 2000).mul (t.add (const 1))).mul (n.add (const 1))).mul (B.add (const 1))).add pw).pow 2)).of_le
    (fun i => prep_cost i.2.1 (cap i.1 i.2.1 i.2.2) i.1.n i.1.t)
  obtain ⟨K,d,hh⟩ := BlameTape.machine_uniform
  have v := ((const K).mul ((((s.add l).add t).add (const 1)).pow d)).of_le
    (fun i => hh i.2.2 (limit (cap i.1 i.2.1 i.2.2) i.1.t) i.1.t)
  let C := fun i : I => checker i.1 i.2.1 i.2.2 (cap i.1 i.2.1 i.2.2)
  have c : Poly z (fun i => (C i).cost) := KeyGenTape.seqCost a v
  have time := c.of_le (fun i => MLoop.time_le_cost (C i))
  have N := ((const 10).mul B).add (const 15)
  have front := ((const ck).mul (((const 200).mul (B.add (const 1))).pow 2)).of_le
    (fun i => pre_cost (cap i.1 i.2.1 i.2.2))
  have carry := ((((const 4).mul N).add (const 15921400)).mul c).of_le
    (fun i => Carry.cost_onFirst_le (C i) (10*cap i.1 i.2.1 i.2.2+15))
  have last := ((const ck).mul ((((((const 2).mul time).add (const 1)).add N).add ((const 40).mul (time.add (const 1)))).pow 2)).of_le
    (fun i => post_cost (C i).time (2*(C i).time+1+(10*cap i.1 i.2.1 i.2.2+15)))
  obtain ⟨A,D,h⟩ := KeyGenTape.seqCost front (KeyGenTape.seqCost carry last)
  exact ⟨A,D,fun p b S => h (p,b,S)⟩

end Foundations.GenericThresholdSig.CombineTape
