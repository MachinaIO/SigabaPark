import Definitions.Def_Foundations_OneAssociatedSigningMachine

open Foundations
open SigabaNeo Cslib Turing OneAssociatedGame
open OneAssociatedSigningInline (host)
open Foundations.OneAssociatedSigningMachine

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : Params) (E : Impl Cipher.sig)
    (ke : W) (b : Bool) (A : Machine 2) (lim j : ℕ) (hl : ∀ q u z,z∈(O (0,q) u).support → z.1.length≤lim)
    (input : W) (u : σ) :
    (machine p E ke b A lim j).runWith O input u =
      ProbOracleComp.runWith O (OneAssociatedStop.select p E ke b (A.machine.runOracle A.time (publicWord p)) [] j) u := by
  exact OneAssociatedSigningMachine.run O p E ke b A lim j hl input u
