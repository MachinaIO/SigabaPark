import Definitions.Def_Foundations_NoncePadNativeTerminal

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open NonceWordFilter (W Signed)
open NoncePadCandidate (fresh history)
open NoncePadTerminal (packet)
open NoncePadTerminalJob (request)
open Foundations.NoncePadNativeTerminal

theorem solution (p : NonceMAC.Params) (I : Impl NonceMAC.sig) (T N B C : ℕ) (k q : W) (s : Signed)
    (hq : q.length≤T) (hs : s.length≤N) (hb : ∀ z∈s,(packet z).length<B)
    (kc : k.length≤C) (qc : q.length≤C) (pc : (NonceMAC.paramsWord p).length≤C) (hc : (history s).length≤C) :
    ((machine p I T N B C).run (encodeTuple [k,q,history s])).map (MAC.Accepts ∘ StreamCipher.dec1)=
      NonceMAC.forgeryWins p I k s q := by
  exact Foundations.NoncePadNativeTerminal.law p I T N B C k q s hq hs hb kc qc pc hc
