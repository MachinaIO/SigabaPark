import Definitions.Def_Foundations_GuardedStateRelay

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open MRoutine EtMR GGMRoutine Yao.HandlerLocal NMAC.Forward
open Foundations.GuardedStateRelay

theorem solution {σ Z : Type} (P : Machine) (S E B : ℕ) (A : Machine 1) (O : Fin 1 × W → StateT σ PMF W)
    (enc : Z → W) (ok : Z → Prop) (start : Z) (good : ok start) (route : W → Z → W × Z)
    (clock : A.time≤S) (storage : ∀ s,ok s → (enc s).length≤E)
    (bounded : ∀ q s,q.length≤A.time → ok s → (route q s).1.length≤B ∧ ok (route q s).2)
    (packet : ∀ q s,q.length≤A.time → ok s → P.run (encodeTuple [q,enc s])=
      PMF.pure (encodeTuple [NMAC.ComparePhase.request (route q s).1 S,enc (route q s).2]))
    (out : ∀ q u,∀ z ∈ (O (0,q) u).support,z.1.length≤S) (x : W) (u : σ) :
    let joint := fun (j : Fin 1 × W) (st : Z × σ) =>
      (O (0,(route j.2 st.1).1) st.2).map fun a => (a.1,(route j.2 st.1).2,a.2)
    (reduction P S E B (enc start) A).runWith O x u=
      (A.runWith joint x (start,u)).map (fun z => (z.1,z.2.2)) := by
  exact Foundations.GuardedStateRelay.law P S E B A O enc ok start good route clock storage bounded packet out x u
