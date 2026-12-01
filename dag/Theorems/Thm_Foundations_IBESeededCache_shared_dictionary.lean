import Definitions.Def_Foundations_IBESeededCache

open Foundations Foundations.IBESeededCache
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM GlueP GGMHM
open ROMKDF ROMKDF.CacheEncoding ROMKDF.CacheReply ROMKDF.HashHandler

theorem Foundations.IBESeededCache.shared_dictionary (h : ROM.Params) (N L : ℕ) (x v : Word) (s : ROM.State) (hx : x.length≤L+1)
    (hv : v.length=h.outLen) (ok : BoundedHost.Good h N L s) (active : s.publicLog.length<N) :
    (IBESeededCache.machine h N L).run (encodeTuple [x,enc N s,v]) =
      PMF.pure (let r := IBEClockedTape.read h v true x s;encodeTuple [r.1,enc N r.2]) := by
  sorry
