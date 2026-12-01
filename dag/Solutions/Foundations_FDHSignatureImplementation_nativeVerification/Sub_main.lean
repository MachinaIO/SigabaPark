import Definitions.Def_Foundations_FDHSignatureImplementation

open Foundations SigabaNeo Cslib ROM FDHSignatureImplementation FDHReachableGame

/-- For every admissible message and generated key, the verifier returns exactly the ROM digest equality bit and rejects all malformed signature widths. -/
theorem solution (h : ROM.Params) (p : Signature.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (k : Word × Word)
    (hk : k∈(TDF.keyGen tp t).support) (f : Word → Word)
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput)
    (eval : ∀ z,z.length=h.outLen → TDF.eval tp t k.1 z=PMF.pure (f z)) :
    Verifies h p (impl h p tp t) k.1 f := by
  exact FDHSignatureImplementation.verifying h p tp t k hk f room eval
