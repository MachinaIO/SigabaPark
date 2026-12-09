import Definitions.Def_Foundations_RSAFDHGeneratedForgery

open Foundations RSAFDHGeneratedForgery
open Classical SigabaNeo Cslib ROM FDHWholeOracle FDHAdaptiveTableSplit RSAFDHAdaptiveAddresses
open FDHGeneratedKeyGame FDHSignatureExperiment RSAFDHMachineGame

/-- For fixed RSA parameters the generated-key ROM forgery indicator is the independent average of the bounded RSA inversion replay over complementary addresses, keys, native coins and FDH hash cells. -/
theorem solution {n : ℕ} [NeZero n] (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation) (A : Machine 2)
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
  exact RSAFDHGeneratedForgery.game h p i A m L e room lens epos hb perm kg gen localLaws
