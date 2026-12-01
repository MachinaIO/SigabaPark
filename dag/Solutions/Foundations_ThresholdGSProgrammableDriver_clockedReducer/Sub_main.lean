import Definitions.Def_Foundations_ThresholdGSProgrammableDriver

open Foundations Foundations.ThresholdGSProgrammableDriver
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM ROMStatefulDriver
variable {e : ℕ}

theorem solution {σ : Type} (A : Machine 3) (N L : ℕ) (query : Plan 3 e) (view init : Machine)
    (O : Fin e × Word → StateT σ PMF Word) (x : Word) (hx : x.length=N) (s : σ) :
    let F := operations query view init
    let J := host F L O
    (reducer A N L query view init).runWith O x s =
      ((J (4,x) ([],s)).bind fun a => (J (3,[]) a.2).bind fun r =>
        A.runWith (fun q => J (q.1.castSucc.castSucc,q.2)) r.1 r.2).map (fun r => (r.1,r.2.2)) := by
  exact Foundations.ThresholdGSProgrammableDriver.execution A N L query view init O x hx s
