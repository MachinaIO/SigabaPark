import Definitions.Def_Foundations_OPRFOneMorePrefetchDriver

open Foundations Foundations.OPRFOneMorePrefetchDriver
open SigabaNeo Cslib Turing MultiTapeMachine QFetch ROM
variable {k ops n : ℕ} {S σ : Type}

theorem solution (A : Machine ops) (n : ℕ) (O : Fin (ops+1) × Word → StateT σ PMF Word) (x : Word) (s : σ) :
    (machine A n).runWith O x s=(calls O n s).bind (fun st => A.runWith (fun q => O (q.1.castSucc,q.2)) x st) := by
  exact Foundations.OPRFOneMorePrefetchDriver.run A n O x s
