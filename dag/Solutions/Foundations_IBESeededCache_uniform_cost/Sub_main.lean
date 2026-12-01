import Definitions.Def_Foundations_IBESeededCache

open Foundations Foundations.IBESeededCache
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM GlueP GGMHM
open ROMKDF ROMKDF.CacheEncoding ROMKDF.CacheReply ROMKDF.HashHandler

theorem solution : ∃ C e : ℕ, ∀ h N L,(IBESeededCache.machine h N L).cost≤C*(h.maxInput+h.outLen+N+L+1)^e := by
  apply IBESeededCache.uniform <;> assumption
