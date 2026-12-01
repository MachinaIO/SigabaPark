import Definitions.Def_Foundations_RSAFDHAdaptiveForgery

open Foundations RSAFDHAdaptiveForgery
open Classical SigabaNeo Cslib ROM FDHMachineStrategy RSAFDHMachineGame FDHGeneratedKeyGame
open FDHAdaptiveJournal FDHSignatureExperiment

/-- At a fixed generated key and ROM table the actual adaptive RSA-FDH signing and verification game gives the bounded RSA reveal forgery event, including malformed candidates. -/
theorem solution {n : ℕ} [NeZero n] (h : ROM.Params) (f : Values h) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk pk : Word) (A : Machine 2) (m w L e : ℕ) (epos : 0<e) (hb : 2^w<n)
    (perm : Function.Bijective (fun x : ZMod n => x^e)) (other : Word → Word) (ys : Msg m → BitString w) :
    let c := plain (n:=n) m w L other
    let v := ((RSAFDHRangeROM.table w e hb perm).symm ys).val
    let test := fun j (x : ZMod n) => decide (x^e=((RSAFDHRangeROM.rank w hb).symm (BitString.equivFin w (ys j))).val)
    (∀ x,Signature.IsMsg p x ↔ (c.message x).isSome) →
    (∀ x,c.hash ys x=FDHWholeOracle.read h f (true,x)) →
    (∀ x j,c.message x=some j → eval h f (first i Signature.Alg.sign p [sk,x])=PMF.pure (c.signature (v j))) →
    (∀ x s,eval h f (first i Signature.Alg.verify p [pk,x,s])=
      PMF.pure (encBit (FDHAdaptiveReplay.verify c.message (residue L) test x s))) →
    ((A.runWith (channel h f i p none sk) (encodeTuple [Signature.paramsWord p,pk]) []).bind
      (outcome h f p i pk)).map (fun z => decide (Signature.Wins p z)) =
      (uniformWord A.time).map fun b => (RSAFDHWordDriver.forge w e hb perm
        (strategy c A (encodeTuple [Signature.paramsWord p,pk]) b) (A.time+1) ys).isSome := by
  exact RSAFDHAdaptiveForgery.ordinary h f p i sk pk A m w L e epos hb perm other ys
