import Definitions.Def_Foundations_Impl_GenericThresholdDec_Machine

/-! # Uniform polynomial cost of generic threshold decryption -/
namespace Foundations.GenericThresholdDec.UniformCost
open SigabaNeo MerkleBounds GGMHM
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {ι : Type} {z : ι → ℕ}
private abbrev ck := KM+6*3^42*65*241
theorem decoded {M : ι → Machine} (h : Poly z (fun i => (M i).cost)) :
    Poly z (fun i => (Wires.decoded (M i)).cost) := by
  have t := h.of_le (fun i => MLoop.time_le_cost (M i))
  exact GenericThresholdSig.KeyGenTape.seqCost h (((const ck).mul (((const 20).mul (t.add (const 1))).pow 2)).of_le
    (fun i => Wires.decode_cost (M i).time))

theorem carry {M : ι → Machine} {N : ι → ℕ} (h : Poly z (fun i => (M i).cost)) (n : Poly z N) :
    Poly z (fun i => (Carry.onFirst (M i) (N i)).cost) :=
  (((((const 4).mul n).add (const 15921400))).mul h).of_le (fun i => Carry.cost_onFirst_le (M i) (N i))

theorem cap {N : ι → ℕ} (n : Poly z N) : Poly z (fun i => Bounds.cap (N i)) :=
  (const 1000).mul (((n.mul n).add n).add (const 1))

structure Inputs where
  p : ThresholdDec.Params
  b : PKE.Params
  S : Impl SecretSharing.sig
  E : Impl PKE.sig
def scale (i : Inputs) := i.p.n+(ThresholdDec.paramsWord i.p).length+(PKE.paramsWord i.b).length+SecretSharing.cost i.S+PKE.cost i.E
abbrev cert (f : Inputs → ℕ) := Poly scale f
abbrev B (i : Inputs) := Bounds.cap (Bounds.size i.p i.b i.S i.E)
theorem size : cert (fun i => Bounds.size i.p i.b i.S i.E) := linear (fun _ => le_rfl)
theorem n : cert (fun i => i.p.n) := linear (by intro;dsimp [scale];omega)
theorem t : cert (fun i => i.p.t) := n.of_le (fun i => i.p.t_le)
theorem pw : cert (fun i => (PKE.paramsWord i.b).length) := linear (by intro;dsimp [scale];omega)
theorem spw : cert (fun i => (SecretSharing.paramsWord words (sp i.p)).length) :=
  ((((const 4).mul n).add (const 3))).of_le (fun i => Bounds.sp_len i.p)
theorem baseCost : cert (fun i => PKE.cost i.E) := linear (by intro;dsimp [scale];omega)
theorem bnd : cert B := cap size

theorem generation : cert (fun i => (GenericThresholdSig.KeyGenTape.machine true (i.E.machine PKE.Alg.keyGen) (encodeTuple [PKE.paramsWord i.b]) i.p.n).cost) := by
  have h : cert (fun i => (i.E.machine PKE.Alg.keyGen).cost) := linear (by intro;dsimp [scale,PKE.cost,Machine.cost];omega)
  have x : cert (fun i => (encodeTuple [PKE.paramsWord i.b]).length) :=
    (((const 2).mul pw).add (const 1)).of_le (by intro;simp [GGM.length_encodeTuple'])
  obtain ⟨K,D,hK⟩ := GenericThresholdSig.KeyGenTape.machine_cost_uniform
  exact ((const K).mul ((((n.add x).add h).add (const 1)).pow D)).of_le (fun i => hK true _ _ _)

theorem encryption : cert (fun i => (Encryption.machine i.p i.b i.S i.E).cost) := by
  have hs : cert (fun i => (i.S.machine SecretSharing.Alg.share).cost) := linear (by intro;dsimp [scale,SecretSharing.cost,Machine.cost];omega)
  have he : cert (fun i => (i.E.machine PKE.Alg.enc).cost) := linear (by intro;dsimp [scale,PKE.cost,Machine.cost];omega)
  have bb := bnd.add (const 1)
  have sPrep := ((const KM).mul ((((const 200).mul bb).add spw).pow 2)).of_le (fun i => ShareInput.prep_cost (B i) (SecretSharing.paramsWord words (sp i.p)))
  have shr := GenericThresholdSig.KeyGenTape.seqCost sPrep (carry (decoded hs) ((const 20).mul bb))
  have jobs := ((const KM).mul (((((const 1000).mul (n.add (const 1))).mul bb).add pw).pow 2)).of_le
    (fun i => MachineBounds.jobs_cost (B i) i.p.n (PKE.paramsWord i.b))
  have lim := n.mul (((const 2).mul baseCost).add (const 1))
  have emit := ((const ck).mul (((const 20).mul (lim.add (const 1))).pow 2)).of_le
    (fun i => Wires.emit_cost false (i.p.n*(2*PKE.cost i.E+1)))
  have batch := GenericThresholdSig.BlameTape.map_cost (decoded he) emit (n.mul ((const 40).mul bb)) n
  exact GenericThresholdSig.KeyGenTape.seqCost shr (GenericThresholdSig.KeyGenTape.seqCost jobs batch)

theorem decryption : cert (fun i => (server i.p i.b i.S i.E).cost) := by
  have he : cert (fun i => (i.E.machine PKE.Alg.dec).cost) := linear (by intro;dsimp [scale,PKE.cost,Machine.cost];omega)
  let D := fun i : Inputs => Wires.decoded (i.E.machine PKE.Alg.dec)
  have d : cert (fun i => (D i).cost) := decoded he
  have h := d.of_le (fun i => MLoop.time_le_cost (D i))
  have r := ((const KM).mul (((((const 1000).mul (n.add (const 1))).mul (bnd.add (const 1))).add pw).pow 2)).of_le
    (fun i => MachineBounds.server_cost (B i) i.p.n (PKE.paramsWord i.b))
  have a := ((const KM).mul (((const 300).mul ((bnd.add h).add (const 1))).pow 2)).of_le
    (fun i => MachineBounds.auth_cost (B i+(D i).time))
  exact GenericThresholdSig.KeyGenTape.seqCost r (GenericThresholdSig.KeyGenTape.seqCost (carry d ((const 20).mul (bnd.add (const 1)))) a)

theorem reconstruction : cert (fun i => (Reconstruct.machine i.p i.S (reconBound i.p i.b i.S i.E)).cost) := by
  have hs : cert (fun i => (i.S.machine SecretSharing.Alg.combine).cost) := linear (by intro;dsimp [scale,SecretSharing.cost,Machine.cost];omega)
  let C := fun i : Inputs => Wires.decoded (i.S.machine SecretSharing.Alg.combine)
  have c : cert (fun i => (C i).cost) := decoded hs
  have ct := c.of_le (fun i => MLoop.time_le_cost (C i))
  have rb := cap (size.add (decryption.of_le (fun i => MLoop.time_le_cost (server i.p i.b i.S i.E))))
  have r := ((const KM).mul (((((const 500).mul (t.add (const 1))).mul (rb.add (const 1))).add spw).pow 2)).of_le
    (fun i => MachineBounds.recon_cost i.p (reconBound i.p i.b i.S i.E))
  have e := ((const ck).mul (((const 20).mul (ct.add (const 1))).pow 2)).of_le (fun i => Wires.emit_cost true (C i).time)
  exact GenericThresholdSig.KeyGenTape.seqCost r (GenericThresholdSig.KeyGenTape.seqCost c e)

theorem implementation_cost : ∃ K d : ℕ, ∀ (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig),
    ThresholdDec.cost p (implementation p b S E) ≤ K*(Bounds.size p b S E)^d := by
  obtain ⟨K,d,h⟩ := ((generation.add encryption).add ((t.add (const 1)).mul decryption)).add reconstruction
  refine ⟨K,d,fun p b S E => le_trans ?_ (h ⟨p,b,S,E⟩)⟩
  let G := GenericThresholdSig.KeyGenTape.machine true (E.machine PKE.Alg.keyGen) (encodeTuple [PKE.paramsWord b]) p.n
  let A := Encryption.machine p b S E
  let D := server p b S E
  let C := Reconstruct.machine p S (reconBound p b S E)
  change G.time+A.time+p.t*D.time+C.time+(G.descLen+A.descLen+D.descLen+C.descLen) ≤ G.cost+A.cost+(p.t+1)*D.cost+C.cost
  unfold Machine.cost
  nlinarith
end Foundations.GenericThresholdDec.UniformCost
