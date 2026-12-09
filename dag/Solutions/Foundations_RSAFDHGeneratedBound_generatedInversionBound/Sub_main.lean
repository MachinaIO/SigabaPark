import Definitions.Def_Foundations_RSAFDHGeneratedBound

open Foundations RSAFDHGeneratedBound
open Classical SigabaNeo Cslib ROM FDHAdaptiveTableSplit FDHWholeOracle RSAFDHAdaptiveAddresses
open FDHGeneratedKeyGame FDHSignatureExperiment RSAFDHMachineGame RSAFDHWordDriver
open RSARevealBounded RSARevealExperiment FDHMachineStrategy

/-- The genuine generated-key RSA-FDH ROM forging probability is at most 2.72 times the clock plus one times the sum of the bounded RSA inversion advantage and the explicit finite sampling error. -/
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
          decide (z^e=((RSAFDHRangeROM.rank h.outLen hb).symm (BitString.equivFin h.outLen (ys j))).val)) x s)))
    (P Q T : ℕ) (hp : P.Prime) (hq : Q.Prime) (hne : P≠Q) (hn : n=P*Q)
    (he : e.Coprime ((P-1)*(Q-1))) (width : n≤4*2^h.outLen) (δ : ℝ)
    (inversionBound : ∀ (outside : (a : {a : Row (h:=h) // ¬atWidth m a}) → Cell (h:=h)) k,
      k∈kg.support → ∀ coins,coins∈(uniformWord A.time).support →
      let S := strategy (plain (n:=n) m h.outLen L (spare m outside)) A
        (encodeTuple [Signature.paramsWord p,k.1]) coins
      (∑ y : ZMod n,finiteSingle A.time e (2^h.outLen) T hb (driver h.outLen hb S) (A.time+1) y)/n ≤ δ) :
    prob (ROMSignature.forgeExp h p i none A) (Signature.Wins p) ≤
      2.72*(A.time+1)*(δ + Fintype.card (Msg m)*(3/4:ℝ)^T) := by
  exact RSAFDHGeneratedBound.bound h p i A m L e room lens epos hb perm kg gen localLaws P Q T hp hq hne hn he width δ inversionBound
