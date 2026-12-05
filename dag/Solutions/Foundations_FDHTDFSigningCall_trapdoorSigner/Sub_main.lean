import Definitions.Def_Foundations_FDHTDFSigningCall

open Foundations SigabaNeo Cslib ROM FDHTDFSigningCall

/-- Fixed-trapdoor full-domain hash signing in the ROM. The native signer issues the private hash call and runs the given inversion machine with the same complete table and logs. -/
theorem solution (h : ROM.Params) (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig) (sk m : Word) (T : ℕ)
    (hm : m.length=T) (valid : m.length≤h.maxInput) (s : State) (good : ROMHashImpl.Sized h s) :
    (signer h p i sk T).runWith (fun q => ROM.hash h false q.2) m s = FDHTDFComponents.sign p i h sk m s := by
  exact FDHTDFSigningCall.run h p i sk m T hm valid s good
