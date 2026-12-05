import Definitions.Def_Foundations_IntersectionComputational

open SigabaNeo Cslib Foundations Foundations.SessionSplice Foundations.IntersectionComputational

theorem solution {n : ℕ} (d N H : ℕ) (xs : List (BitString n))
    (session : BitString n → PMF Wd) (sim : PMF Wd) (hm : ∀ x, fits N (session x))
    (hn : fits N sim) (hs : ∀ x, localBits d (session x) sim) (own : Wd) (ho : own.length ≤ H) (A : Machine) :
    |accept (game session xs own A) -
      accept (game (fun _ : Unit => sim) (List.replicate xs.length ()) own A)| ≤
      xs.length*delta d N (H+xs.length*(2*N+1)) A := by
  exact honest_server d N H xs session sim hm hn hs own ho A
