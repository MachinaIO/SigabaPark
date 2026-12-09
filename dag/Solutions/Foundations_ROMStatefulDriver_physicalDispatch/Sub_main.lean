import Definitions.Def_Foundations_ROMStatefulDriver

open Foundations Foundations.ROMStatefulDriver
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing CSM MRoutine EtMR ROM
open NonceRouteWorkspace
variable {a e : ℕ}
variable {σ : Type}

theorem solution (F : Plan a e) (A : Machine a) (L : ℕ) (init x : Word) (O : Fin e × Word → StateT σ PMF Word) (u : σ) :
    (ROMStatefulDriver.machine F A L init).runWith O x u=(A.runWith (host F L O) x (init,u)).map (fun r => (r.1,r.2.2)) := by
  exact Foundations.ROMStatefulDriver.run F A L init x O u
