import Definitions.Def_Foundations_GuardedSilentPort

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open MRoutine EtMR GGMRoutine Yao.HandlerLocal NMAC.Forward
open Foundations.GuardedSilentPort

theorem solution {σ : Type} (P : Machine) (S E B : ℕ) (O : Fin 1 × W → StateT σ PMF W)
    (q log x next : W) (hq : q.length≤S) (hl : log.length≤E) (hx : x.length≤B) (hn : next.length≤E)
    (hp : P.run (encodeTuple [q,log])=PMF.pure (encodeTuple [NMAC.ComparePhase.request x S,next]))
    (len : ∀ u,∀ z ∈ (O (0,x) u).support,z.1.length≤S) :
    Relay.FwdRuns O (port P S E B) (Inline.layout q [] log)
      (fun u => if next=[] then PMF.pure (Inline.layout q [] [],u) else
        (O (0,x) u).map fun z => (Inline.layout q z.1 next,z.2)) := by
  exact Foundations.GuardedSilentPort.call P S E B O q log x next hq hl hx hn hp len
