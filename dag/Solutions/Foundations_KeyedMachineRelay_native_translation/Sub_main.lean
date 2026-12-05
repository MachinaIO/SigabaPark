import Definitions.Def_Foundations_KeyedMachineRelay

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open MRoutine EtMR GGMRoutine Yao.HandlerLocal NMAC.Forward
open KeyedRelayPacket (W packet packet_law)
open EncodedPRFForward (joined)
open Foundations.KeyedMachineRelay

theorem solution {σ : Type} (M : Machine) (e : W → W) (A : Machine 1) (B L : ℕ)
    (computes : ∀ q : W,q.length ≤ A.time → M.run q=PMF.pure (e q))
    (size : ∀ q : W,q.length ≤ A.time → (e q).length ≤ B)
    (O : Fin 1 × W → StateT σ PMF W) (len : ∀ q u,∀ z ∈ (O (0,e q) u).support,z.1.length ≤ L)
    (x : W) (u : σ) :
    (reduction M A B L).cost ≤ overhead M A.time B L*A.cost ∧
    (reduction M A B L).runWith O x u = (A.runWith (joined O e) x ((),u)).map (fun z => (z.1,z.2.2)) := by
  exact Foundations.KeyedMachineRelay.law M e A B L computes size O len x u
