import Definitions.Def_Foundations_Impl_GenericThresholdDecC_GuardedLaws

/-! # Uniform construction cost of the canonical threshold decryptor -/
namespace Foundations.GenericThresholdDecC
open SigabaNeo MerkleBounds SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM GlueP GGMHM
open GenericThresholdDec.UniformCost (Inputs scale cert)

theorem base_cost : cert (fun i => PKE.cost (base i.b i.E)) := by
  let D := fun i : Inputs => GenericThresholdDec.Wires.decoded (i.E.machine PKE.Alg.dec)
  have ed : cert (fun i => (i.E.machine PKE.Alg.dec).cost) := linear (by intro;dsimp [scale,PKE.cost,Machine.cost];omega)
  have hd : cert (fun i => (D i).cost) := GenericThresholdDec.UniformCost.decoded ed
  have t := hd.of_le (fun i => MLoop.time_le_cost (D i))
  have lens : cert (fun i => (encFinset i.b.msgLens).length) := GenericThresholdDec.UniformCost.pw.of_le (by
    intro i; simp [PKE.paramsWord,GGM.length_encodeTuple'];omega)
  have hc := ((const (GGMHM.KM+6*3^42*65*241)).mul (((const 100).mul ((t.add lens).add (const 1))).pow 2)).of_le
    (fun i => CanonicalMachine.cost i.b (D i).time)
  have cost := GenericThresholdSig.KeyGenTape.seqCost hd hc
  apply (GenericThresholdDec.UniformCost.baseCost.add cost).of_le
  intro i
  change (i.E.machine PKE.Alg.keyGen).time+(i.E.machine PKE.Alg.enc).time+(baseDec i.b i.E).time+
    ((i.E.machine PKE.Alg.keyGen).descLen+(i.E.machine PKE.Alg.enc).descLen+(baseDec i.b i.E).descLen) ≤ PKE.cost i.E+(baseDec i.b i.E).cost
  unfold PKE.cost Machine.cost;omega

private theorem post_cost (T : ℕ) : (ServerGuard.post T).cost ≤
    (GGMHM.KM+6*3^42*65*241)*(100*(T+1))^2 := by
  apply (GlueP.cost_boundedM_le _ (ServerGuard.shape ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [ServerGuard.postP,pcount,pcount_rdN,pcount_putW,GGM.length_encodeTuple']
  omega

theorem guarded_cost : ∃ K d : ℕ, ∀ (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig), ThresholdDec.cost p (guarded p b S E) ≤ K*(GenericThresholdDec.Bounds.size p b S E)^d := by
  let M := fun i : Inputs => GenericThresholdDec.server i.p i.b i.S i.E
  let B := GenericThresholdDec.UniformCost.B
  have n := GenericThresholdDec.UniformCost.n
  have N := GenericThresholdDec.UniformCost.bnd
  have m := GenericThresholdDec.UniformCost.decryption
  have t := m.of_le (fun i => MLoop.time_le_cost (M i))
  let C := GGMHM.KM+6*3^42*65*241
  have pre := ((const C).mul (((((const 200).mul (n.add (const 1))).mul ((N.add GenericThresholdDec.UniformCost.baseCost).add (const 1)))).pow 2)).of_le
    (fun i => PacketGuard.cost (B i) i.p.n (PKE.cost i.E))
  have post := ((const C).mul (((const 100).mul (t.add (const 1))).pow 2)).of_le (fun i => post_cost (M i).time)
  have D := GenericThresholdSig.KeyGenTape.seqCost pre (GenericThresholdSig.KeyGenTape.seqCost
    (GenericThresholdDec.UniformCost.carry m (((const 2).mul N).add (const 2))) post)
  obtain ⟨K,d,h⟩ := ((GenericThresholdDec.UniformCost.generation.add GenericThresholdDec.UniformCost.encryption).add
    ((GenericThresholdDec.UniformCost.t.add (const 1)).mul D)).add GenericThresholdDec.UniformCost.reconstruction
  refine ⟨K,d,fun p b S E => le_trans ?_ (h ⟨p,b,S,E⟩)⟩
  let G := GenericThresholdSig.KeyGenTape.machine true (E.machine PKE.Alg.keyGen) (encodeTuple [PKE.paramsWord b]) p.n
  let A := GenericThresholdDec.Encryption.machine p b S E
  let I : Inputs := ⟨p,b,S,E⟩
  let V := ServerGuard.server (B I) p.n (PKE.cost E) (M I)
  let R := GenericThresholdDec.Reconstruct.machine p S (GenericThresholdDec.reconBound p b S E)
  change G.time+A.time+p.t*V.time+R.time+(G.descLen+A.descLen+V.descLen+R.descLen) ≤ G.cost+A.cost+(p.t+1)*V.cost+R.cost
  unfold Machine.cost; nlinarith

theorem implementation_cost : ∃ K d : ℕ, ∀ (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig), ThresholdDec.cost p (implementation p b S E) ≤ K*(GenericThresholdDec.Bounds.size p b S E)^d := by
  obtain ⟨K,d,h⟩ := guarded_cost
  have sc : cert (fun i => GenericThresholdDec.Bounds.size i.p i.b i.S (base i.b i.E)) :=
    (GenericThresholdDec.UniformCost.size.add base_cost).of_le (by intro i;unfold GenericThresholdDec.Bounds.size;omega)
  have cost := ((const K).mul (sc.pow d)).of_le (fun i => h i.p i.b i.S (base i.b i.E))
  obtain ⟨C,D,hc⟩ := cost
  exact ⟨C,D,fun p b S E => hc ⟨p,b,S,E⟩⟩

end Foundations.GenericThresholdDecC
