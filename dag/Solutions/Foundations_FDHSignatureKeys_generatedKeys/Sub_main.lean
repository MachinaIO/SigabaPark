import Definitions.Def_Foundations_FDHSignatureKeys

open Foundations SigabaNeo Cslib ROM FDHSignatureKeys

/-- The compiled signature initializer samples exactly the native TDP key pair and preserves the ROM state. -/
theorem solution (p : Signature.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (h : ROM.Params)
    (i : ROMSignature.Implementation) (hk : i.machine Signature.Alg.keyGen=machine p tp t) (s : State) :
    ROMSignature.keyGen h p i s=(TDF.keyGen tp t).map (fun z => (z,s)) := by
  exact FDHSignatureKeys.generated p tp t h i hk s
