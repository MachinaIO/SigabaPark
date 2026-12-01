import Definitions.Def_Foundations_RSAFDHSigningCall

open Foundations SigabaNeo Cslib ROM RSAFDHSigningCall

/-- Ordinary RSA-FDH signing on one native ROM channel. At a fixed key every admitted request returns the modular root of its one-based hash representative with the exact original table and logs. -/
theorem solution (h : ROM.Params) (T L E n d : ℕ) (m : Word) (s : State) (hm : m.length=T)
    (ad : m.length≤h.maxInput) (good : ROMHashImpl.Sized h s) (hn : n<2^L) (hb : 2^h.outLen<n) (hd : d<2^E) :
    (ordinary T h.outLen L E n d).runWith (fun q => ROM.hash h false q.2) m s =
      (ROM.hash h false m s).map (Prod.map (root L n d) id) := by
  exact RSAFDHSigningCall.ordinaryLaw h T L E n d m s hm ad good hn hb hd
