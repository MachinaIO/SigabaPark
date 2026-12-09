import Definitions.Def_Foundations_FDHNativeSignature

open Foundations SigabaNeo Cslib ROM FDHNativeSignature

/-- On generated signature inputs with a well-sized ROM table the compiled signer hashes the parsed message and executes the TDP inversion machine under the parsed secret key. -/
theorem solution (h : ROM.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (T : ℕ)
    (sp sk m : Word) (s : State) (ad : m.length≤h.maxInput) (good : ROMHashImpl.Sized h s)
    (fit : (encodeTuple [sp,sk,m]).length≤T) :
    (signer tp t T h.outLen).runWith (fun q => ROM.hash h false q.2) (encodeTuple [sp,sk,m]) s =
      (ROM.hash h false m s).bind (fun r =>
        ((t.machine TDF.Alg.invert).run (encodeTuple [TDF.paramsWord tp,sk,r.1])).map (fun w => (w,r.2))) := by
  exact FDHNativeSignature.signRun h tp t T sp sk m s ad good fit
