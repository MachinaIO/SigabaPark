import Definitions.Def_Foundations_FDHTDFGameBridge

open Foundations FDHTDFGameBridge
open SigabaNeo Cslib ROM FDHDynamicSlot FDHDynamicExtraction
open FDHNativeSigningJournal FDHNativeGeneratedGame FDHDynamicGame
open Foundations.FDHTDFGameBridge

/-- The actual TDF one-wayness experiment charges any inverter realizing the dynamic challenge execution law, with one index chosen before key generation and scheme laws restricted to well-sized hash tables. -/
theorem solution (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (f inv : (Word × Word) → Word → Word) (A : Machine 2)
    (gen : ROMSignature.keyGen h p i empty=(TDF.keyGen tp t).map (fun k => (k,empty)))
    (methods : ∀ k∈(TDF.keyGen tp t).support,FDHReachableGame.Signs h p i k.2 (inv k) ∧ FDHReachableGame.Verifies h p i k.1 (f k) ∧
      (uniformWord h.outLen).map (f k)=uniformWord h.outLen ∧ Function.LeftInverse (inv k) (f k))
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput)
    (sample : ∀ k∈(TDF.keyGen tp t).support,TDF.samp tp t k.1=uniformWord h.outLen)
    (eval : ∀ k∈(TDF.keyGen tp t).support,∀ x∈(uniformWord h.outLen).support,TDF.eval tp t k.1 x=PMF.pure (f k x))
    (B : Fin (A.time+1) → Machine)
    (run : ∀ j k,k∈(TDF.keyGen tp t).support → ∀ x∈(uniformWord h.outLen).support,
      (B j).run (encodeTuple [TDF.paramsWord tp,k.1,f k x]) =
        (A.runWith (FDHDynamicSlot.host h (allowed p) (f k) (f k x))
          (encodeTuple [Signature.paramsWord p,k.1]) (.waiting j,empty)).map (fun r => candidate r.1))
    (hard : TDF.OneWay tp t) :
    ∃ j,WinBits tp.secBits ((A.time+1)*(B j).cost) (prob (ROMSignature.forgeExp h p i none A) (Signature.Wins p)) := by
  exact FDHTDFGameBridge.security h p i tp t f inv A gen methods room sample eval B run hard
