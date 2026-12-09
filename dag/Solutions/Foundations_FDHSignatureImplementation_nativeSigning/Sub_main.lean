import Definitions.Def_Foundations_FDHSignatureImplementation

open Foundations SigabaNeo Cslib ROM FDHSignatureImplementation FDHReachableGame

/-- For every admissible message and generated key, signing hashes the parsed message and applies the actual trapdoor permutation inverse. -/
theorem solution (h : ROM.Params) (p : Signature.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (k : Word × Word)
    (hk : k∈(TDF.keyGen tp t).support) (inv : Word → Word)
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput)
    (inverse : ∀ y,y.length=h.outLen → TDF.invert tp t k.2 y=PMF.pure (inv y)) :
    Signs h p (impl h p tp t) k.2 inv := by
  exact FDHSignatureImplementation.signing h p tp t k hk inv room inverse
