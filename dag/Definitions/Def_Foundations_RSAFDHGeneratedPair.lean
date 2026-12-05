import Definitions.Def_Foundations_RSAFDHAdaptiveSalt

/-! # Genuine adaptive randomized RSA-FDH experiment with generated keys
The signing bit can depend on the generated secret key and the queried
message. Both salted images come from the actual shared table. The score
is exactly the bounded paired honest game, averaged over the table,
supported native keys and machine coins. -/
namespace Foundations.RSAFDHGeneratedPair
open Classical SigabaNeo Cslib ROM FDHWholeOracle FDHGeneratedKeyGame FDHSignatureExperiment
open RSAFDHMachineGame RSAFDHAdaptiveSalt
variable {n : ℕ} [NeZero n]

theorem game (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (A : Machine 2) (m L e : ℕ) (room : 2*m+4≤h.maxInput) (lens : p.msgLens={m})
    (epos : 0<e) (hb : 2^h.outLen<n) (perm : Function.Bijective (fun x : ZMod n => x^e))
    (bits : (Word × Word) → Msg m → Bool)
    (methods : ∀ (f : Values h) k,k∈(eval h f (keys i p)).support →
      let xs := roots h m e room hb perm f
      let c := pair m h.outLen L hb (fun w => FDHWholeOracle.read h f (true,w))
      let v := RSAFDHBranch.signed (fun j b => xs (j,b)) (bits k)
      (∀ x j,c.message x=some j → eval h f (first i Signature.Alg.sign p [k.2,x])=PMF.pure (c.signature (v j))) ∧
      ∀ x s,eval h f (first i Signature.Alg.verify p [k.1,x,s])=PMF.pure (encBit
        (FDHAdaptiveReplay.verify c.message (RSAFDHAdaptiveForgery.taggedRoot L)
          (fun j (z : Bool × ZMod n) => decide (z.2^e=xs (j,z.1)^e)) x s))) :
    (ROMSignature.forgeExp h p i none A).map (fun z => decide (Signature.Wins p z)) =
      (Probability.PMF.pi (fun _ : Address h.maxInput => Probability.PMF.uniformOfFintype (BitString h.outLen))).bind fun f =>
      (eval h f (keys i p)).bind fun k => (uniformWord A.time).map fun coins =>
        decide (RSAFDHPairedBound.honest e (FDHMachineStrategy.strategy
          (pair m h.outLen L hb (fun w => FDHWholeOracle.read h f (true,w))) A
          (encodeTuple [Signature.paramsWord p,k.1]) coins) (A.time+1) (roots h m e room hb perm f) (bits k)=1) := by
  rw [generated,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext f
  rw [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  obtain ⟨sg,ver⟩ := methods f k hk
  apply RSAFDHAdaptiveForgery.paired _ _ _ _ _ _ A m h.outLen L e epos hb _ _ (bits k)
  · intro j b;exact positive h m e room hb perm f (j,b)
  · intro x
    change (x.length∈p.msgLens) ↔ (RSAFDHMachineGame.read m x).isSome
    by_cases eq : x.length=m <;> simp [lens,RSAFDHMachineGame.read,eq]
  · exact publicRead h m L e room hb perm f
  · exact sg
  · exact ver
end Foundations.RSAFDHGeneratedPair
