import Definitions.Def_Foundations_FDHSignatureCorrect

open Foundations SigabaNeo Cslib ROM FDHSignatureImplementation FDHNativeSecurity FDHSignatureCorrect

/-- For every generated key pair and every admissible message, every supported native signing result verifies under the same shared ROM. -/
theorem Foundations.FDHSignatureCorrect.perfectCorrectness (h : ROM.Params) (p : Signature.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig)
    (D : FullDomain h tp t) (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) :
    ROMSignature.Correct h p (impl h p tp t) := by sorry
