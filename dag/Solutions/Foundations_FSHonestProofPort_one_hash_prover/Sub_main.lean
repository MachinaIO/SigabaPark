import Definitions.Def_Foundations_FSHonestProofPort

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM SigmaProtocol FiatShamirROMProgramming
open FSProverRoutes OPRFOneMorePairResult
open Foundations.FSHonestProofPort

theorem solution  {R : Relation} (h : ROM.Params) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (n : ℕ) (x : R.X) (y : R.Y) (s : ROM.State) (pw : (SigmaProtocol.paramsWord R p).length≤n)
    (hx : (R.encX x).length≤n) (hy : (R.encY y).length≤n) (cm : (I.machine Alg.commit).time≤n)
    (rs : (I.machine Alg.respond).time≤n) (hlen : h.outLen≤n) (table : ∀ e∈s.table,e.2.length≤n) :
    (machine I n).runWith (fun q => ROM.hash h false q.2) (encoded (SigmaProtocol.paramsWord R p) (R.encX x) (R.encY y)) s=
      FiatShamirROMProgramming.real p I h x y s (R.encY y) := by
  classical
  exact FSHonestProofPort.complete h p I n x y s pw hx hy cm rs hlen table
