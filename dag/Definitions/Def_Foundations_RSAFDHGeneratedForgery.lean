import Definitions.Def_Foundations_RSAFDHAdaptiveAddresses
import Definitions.Def_Foundations_RSAFDHAdaptiveForgery

/-! # Exact generated-key ROM forgery experiment for fixed-modulus RSA-FDH
The complementary table, native key generator, independent signing-domain
table and native private coins are sampled separately. The remaining
hypotheses concern the signer and verifier at supported keys. -/
namespace Foundations.RSAFDHGeneratedForgery
open Classical SigabaNeo Cslib ROM FDHWholeOracle FDHAdaptiveTableSplit RSAFDHAdaptiveAddresses
open FDHGeneratedKeyGame FDHSignatureExperiment RSAFDHMachineGame
variable {n : ℕ} [NeZero n]

theorem game (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation) (A : Machine 2)
    (m L e : ℕ) (room : m≤h.maxInput) (lens : p.msgLens={m})
    (epos : 0<e) (hb : 2^h.outLen<n) (perm : Function.Bijective (fun x : ZMod n => x^e))
    (kg : PMF (Word × Word)) (gen : ∀ f,eval h f (keys i p)=kg)
    (localLaws : ∀ (inside : (a : {a : Row (h:=h) // atWidth m a}) → Cell (h:=h))
      (outside : (a : {a : Row (h:=h) // ¬atWidth m a}) → Cell (h:=h)) (k : Word × Word),k∈kg.support →
      let f := merge (atWidth m) inside outside
      let ys := fun j => inside (slice m room j)
      let roots := ((RSAFDHRangeROM.table h.outLen e hb perm).symm ys).val
      let c := plain (n:=n) m h.outLen L (spare m outside)
      (∀ x j,c.message x=some j → eval h f (first i Signature.Alg.sign p [k.2,x])=PMF.pure (c.signature (roots j))) ∧
      ∀ x s,eval h f (first i Signature.Alg.verify p [k.1,x,s])=PMF.pure (encBit
        (FDHAdaptiveReplay.verify c.message (residue L) (fun j (z : ZMod n) =>
          decide (z^e=((RSAFDHRangeROM.rank h.outLen hb).symm (BitString.equivFin h.outLen (ys j))).val)) x s))) :
    (ROMSignature.forgeExp h p i none A).map (fun z => decide (Signature.Wins p z)) =
      (Probability.PMF.pi (fun _ : {a : Row (h:=h) // ¬atWidth m a} => Probability.PMF.uniformOfFintype (Cell (h:=h)))).bind
      fun outside => kg.bind fun k => (uniformWord A.time).bind fun coins =>
      (Probability.PMF.pi (fun _ : Msg m => Probability.PMF.uniformOfFintype (Cell (h:=h)))).map
        fun ys => (RSAFDHWordDriver.forge h.outLen e hb perm
          (FDHMachineStrategy.strategy (plain (n:=n) m h.outLen L (spare m outside)) A
            (encodeTuple [Signature.paramsWord p,k.1]) coins) (A.time+1) ys).isSome := by
  rw [FDHAdaptiveTableSplit.signature _ _ _ _ (atWidth m),PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext outside
  simp only [PMF.map_bind,gen]
  rw [PMF.bind_comm]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  rw [←independent m room]
  simp only [PMF.map_comp]
  conv_rhs => simp only [←PMF.bind_pure_comp]; rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext inside
  rw [←PMF.map_bind]
  change _=(uniformWord A.time).bind (PMF.pure ∘ (fun coins =>
    (RSAFDHWordDriver.forge h.outLen e hb perm
      (FDHMachineStrategy.strategy (plain (n:=n) m h.outLen L (spare m outside)) A
        (encodeTuple [Signature.paramsWord p,k.1]) coins) (A.time+1) (fun j => inside (slice m room j))).isSome))
  rw [PMF.bind_pure_comp]
  obtain ⟨sg,ver⟩ := localLaws inside outside k hk
  apply RSAFDHAdaptiveForgery.ordinary _ _ _ _ _ _ _ m h.outLen L e epos hb perm (spare m outside) _
  · intro x
    change (x.length∈p.msgLens) ↔ (RSAFDHMachineGame.read m x).isSome
    by_cases eq : x.length=m <;> simp [lens,RSAFDHMachineGame.read,eq]
  · exact publicRead m L room inside outside
  · exact sg
  · exact ver
end Foundations.RSAFDHGeneratedForgery
