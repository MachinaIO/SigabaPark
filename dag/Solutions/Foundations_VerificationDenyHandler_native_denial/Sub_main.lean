import Definitions.Def_Foundations_VerificationDenyHandler

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine
open VerificationReplay (W Signed)
open VerificationDenyTape (program history pair flags)
open Foundations.VerificationDenyHandler

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : MAC.Params) (T N B C : ℕ) (q : W) (s : Signed)
    (hq : q.length≤T) (hs : s.length≤N) (hb : ∀ z ∈ s,(pair z).length<B)
    (hc : q.length≤C) (hl : (history s).length≤C) :
    Relay.FwdRuns O (handler p T N B C) (Inline.layout (m:=3) q [] (history s))
      (fun u => PMF.pure (Inline.layout q (if VerificationSelector.fresh p q s then encBit false else []) (history s),u)) := by
  exact Foundations.VerificationDenyHandler.law O p T N B C q s hq hs hb hc hl
