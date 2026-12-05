import Definitions.Def_Foundations_RSAFDHAdaptiveForgery

open Foundations RSAFDHAdaptiveForgery
open Classical SigabaNeo Cslib ROM FDHMachineStrategy RSAFDHMachineGame FDHGeneratedKeyGame
open FDHAdaptiveJournal FDHSignatureExperiment

/-- At a fixed generated key, paired ROM table and signing bits the actual randomized RSA-FDH signing and verification game gives the paired honest event for the native adaptive machine. -/
theorem solution {n : ℕ} [NeZero n] (h : ROM.Params) (f : Values h) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk pk : Word) (A : Machine 2) (m w L e : ℕ) (epos : 0<e) (hb : 2^w<n)
    (other : Word → Word) (xs : Msg m × Bool → ZMod n) (bits : Msg m → Bool)
    (positive : ∀ j b,xs (j,b)^e≠0) :
    let c := pair m w L hb other
    let ys := fun j b => xs (j,b)^e
    let v := RSAFDHBranch.signed (fun j b => xs (j,b)) bits
    let test := fun j (z : Bool × ZMod n) => decide (z.2^e=ys j z.1)
    (∀ x,Signature.IsMsg p x ↔ (c.message x).isSome) →
    (∀ x,c.hash ys x=FDHWholeOracle.read h f (true,x)) →
    (∀ x j,c.message x=some j → eval h f (first i Signature.Alg.sign p [sk,x])=PMF.pure (c.signature (v j))) →
    (∀ x s,eval h f (first i Signature.Alg.verify p [pk,x,s])=
      PMF.pure (encBit (FDHAdaptiveReplay.verify c.message (taggedRoot L) test x s))) →
    ((A.runWith (channel h f i p none sk) (encodeTuple [Signature.paramsWord p,pk]) []).bind
      (outcome h f p i pk)).map (fun z => decide (Signature.Wins p z)) =
      (uniformWord A.time).map fun coins => decide (RSAFDHPairedBound.honest e
        (strategy c A (encodeTuple [Signature.paramsWord p,pk]) coins) (A.time+1) xs bits=1) := by
  exact RSAFDHAdaptiveForgery.paired h f p i sk pk A m w L e epos hb other xs bits positive
