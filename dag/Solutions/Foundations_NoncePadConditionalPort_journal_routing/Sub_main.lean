import Definitions.Def_Foundations_NoncePadConditionalPort

open SigabaNeo Cslib Foundations
open Foundations.NoncePadConditionalPort

theorem solution {σ : Type} (P : Machine) (S E B : ℕ) (O : Fin 1 × W → StateT σ PMF W)
    (send : Bool) (q log x next : W) (hq : q.length≤S) (hl : log.length≤E) (hx : x.length≤B) (hn : next.length≤E)
    (hp : P.run (encodeTuple [q,log])=PMF.pure (encodeTuple [(if send then NMAC.ComparePhase.request x S else []),next]))
    (len : send=true → ∀ u,∀ z ∈ (O (0,x) u).support,z.1.length≤S) :
    Relay.FwdRuns O (port P S E B) (Inline.layout q [] log)
      (fun u => if !send then PMF.pure (Inline.layout q [] next,u) else
        (O (0,x) u).map fun z => (Inline.layout q z.1 next,z.2)) := by
  exact Foundations.NoncePadConditionalPort.call P S E B O send q log x next hq hl hx hn hp len
