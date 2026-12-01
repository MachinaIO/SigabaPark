import Definitions.Def_Foundations_RSAFDHSigningCall

open Foundations SigabaNeo Cslib ROM RSAFDHSigningCall

/-- Randomized RSA-FDH signing on one native ROM channel. A well-formed one-bit PRF selects the framed branch, and the machine returns the identical bit paired with the correct modular root with zero statistical loss. -/
theorem solution (h : ROM.Params) (p : PRF.Params) (i : SigabaNeo.Impl PRF.sig) (k m : Word)
    (wf : PRF.WellFormed p i) (hk : k.length=p.keyLen) (hm : m.length=p.inLen) (out : p.outLen=1)
    (room : 2*p.inLen+4≤h.maxInput) (L E n d : ℕ) (s : State) (good : ROMHashImpl.Sized h s)
    (hn : n<2^L) (hb : 2^h.outLen<n) (hd : d<2^E) :
    (salted p i k h.outLen L E n d).runWith (fun q => ROM.hash h false q.2) m s =
      (PRF.eval p i k m).bind fun b => (ROM.hash h false (RSAFDHSaltMachine.coord b m) s).map
        (fun a => (encodeTuple [b,root L n d a.1],a.2)) := by
  exact RSAFDHSigningCall.saltedLaw h p i k m wf hk hm out room L E n d s good hn hb hd
