import Definitions.Def_Foundations_PKEHeaderLogMachine

open Foundations.PKE Foundations.PKE.HeaderReplay Foundations.PKE.AuthenticatedHeader SigabaNeo SigabaNeo.Tape Cslib

/-- The replay classifier implements the exact-pair and ciphertext-only checks of the header decryption oracle and runs in uniformly bounded polynomial time on bounded logs. -/
theorem Foundations.PKE.HeaderReplay.compiled_uniform :
    ∃ K e : ℕ, ∀ (W n M : ℕ) (L : Log) (c d : List Bool) (s : Store 42),
      L.length ≤ n → (∀ z∈L,(entry z).length<W ∧ z.1.length<W) →
      s 0=pairLog L → s 1=entry (c,d) → s 2=cipherLog L → s 3=c →
      Fits s (fun _ => M) →
      (check W n).run s 4 = classOf L c d ∧
      (check W n).compile.RunsWords [] s [] (K*(W+n+M+1)^e)
        (ProbOracleComp.sample ((check W n).denote s)) id (fun _ => []) := by
  sorry
