import Definitions.Def_Foundations_PKEHeaderLogMachine

open Foundations.PKE Foundations.PKE.HeaderReplay Foundations.PKE.AuthenticatedHeader SigabaNeo SigabaNeo.Tape Cslib

theorem solution :
    ∃ K e : ℕ, ∀ (W n M : ℕ) (L : Log) (c d : List Bool) (s : Store 42),
      L.length ≤ n → (∀ z∈L,(entry z).length<W ∧ z.1.length<W) →
      s 0=pairLog L → s 1=entry (c,d) → s 2=cipherLog L → s 3=c →
      Fits s (fun _ => M) →
      (check W n).run s 4 = classOf L c d ∧
      (check W n).compile.RunsWords [] s [] (K*(W+n+M+1)^e)
        (ProbOracleComp.sample ((check W n).denote s)) id (fun _ => []) := by
  refine ⟨4000,4,?_⟩
  intro W n M L c d s hn hw h0 h1 h2 h3 hcap
  refine ⟨law W n L c d s hn hw h0 h1 h2 h3,(compiled W n M s hcap).mono ?_⟩
  ring_nf
  omega
