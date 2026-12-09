import Definitions.Def_Foundations_FDHChallengeCache

open Foundations FDHChallengeCache
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM
open GlueP GGMHM ElGamalM ROMKDF ROMKDF.CacheEncoding FDHSharedCache

/-- The closed seeded ROM cache reads its planted image from a genuine TDF challenge and reproduces an adaptive two-port transcript. -/
theorem solution (h : ROM.Params) (A : Machine 2) (input m : Word) (p : TDF.Params) (t : TDF.Instance) (V : ℕ)
    (fit : (TDF.view p t).length≤V) (hm : m.length≤h.maxInput) (hy : t.y.length=h.outLen) :
    (packet h A input m V).run (TDF.view p t) =
      (A.runWith (fun q => ROM.hash h true q.2) input (seed m t.y)).map Prod.fst := by
  exact FDHChallengeCache.challenge h A input m p t V fit hm hy
