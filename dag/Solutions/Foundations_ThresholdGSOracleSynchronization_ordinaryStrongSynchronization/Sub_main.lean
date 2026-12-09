import Definitions.Def_Foundations_ThresholdGSOracleSynchronization

open Foundations Foundations.ThresholdGSOracleSynchronization
open SigabaNeo Cslib ROM ThresholdGSROMCCA ThresholdGSSharedStrong ThresholdElGamalFull
variable {q : ℕ} [Fact q.Prime] {G : Type} [CommGroup G] {S : Type}

theorem solution {α : Type} (I : Suite G q) (H : Word → Word) (K : Word → StateT S PMF Word)
    (inv : S → Prop) (ok : Faithful H K inv) (g pk : G) (bit : Bool) (decrypt : G → G)
    (A : ProbOracleComp (Repl G (Option G)) α) (ban : Finset Word) (s : S) (hs : inv s) :
    (ProbOracleComp.runWith (ordinary I K g pk bit decrypt) A (ban,s)).map
        (fun r => (r.1,r.2.1)) =
      ProbOracleComp.runWith (host I H g pk bit none (fun v => pure (some (decrypt v)))) A ban := by
  exact Foundations.ThresholdGSOracleSynchronization.adaptive I H K inv ok g pk bit decrypt A ban s hs
