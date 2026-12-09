import Definitions.Def_Foundations_FDHNativeSigningJournal

open Foundations FDHNativeSigningJournal
open SigabaNeo Cslib ROM FDHROM FDHSignatureExperiment

/-- Erasing the native signature journal gives exactly the two-port FDH ROM oracle for every adaptive machine at supported signing keys. -/
theorem Foundations.FDHNativeSigningJournal.nativeSigningLaw (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk : Word) (inv : Word → Word) (sign : Signing h p i sk inv)
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) (A : Machine 2) (input : Word) :
    (A.runWith (port h p i sk) input ([],empty)).map (Prod.map id Prod.snd) =
      A.runWith (real h (allowed p) inv) input empty := by sorry
