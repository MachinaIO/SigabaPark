import Definitions.Def_Foundations_RSARevealRuntime

open Foundations Foundations.RSARevealRuntime SigabaNeo

theorem solution (A : Machine 1) (P S : ℕ) (pub : W) (rows : List W)
    (hp : pub.length≤P) (hs : (state pub rows).length≤S) :
    (machine A P S rows.length).run (state pub rows)=
      (A.runWith (fun q (_ : Unit) => PMF.pure (get q.2 0 rows,())) pub ()).map
        (fun z => SigabaNeo.Inline.pairOut z.1 (state pub rows)) := by
  exact Foundations.RSARevealRuntime.execution A P S pub rows hp hs
