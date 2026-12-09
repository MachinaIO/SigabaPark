import Definitions.Def_Foundations_DHROMInteractiveLog

open Foundations DHROMInteractiveLog
open SigabaNeo Cslib ROM DHROMDecisionHash DHSigncryptionROM DLog

/-- Recording public ROM addresses in an interactive DH client preserves its full joint output and the state of every live decision oracle. -/
theorem Foundations.DHROMInteractiveLog.liveQueryTranscript {k : ℕ} {U α : Type} (h : ROM.Params) (O : Fin k × Word → StateT U PMF Word)
    (C : Client k α) (s : State × U) :
    let H := DHROMDecisionHash.host (ROM.hash h true) O
    ProbOracleComp.runWith H (recordCalls C s.1.publicLog) s =
      (ProbOracleComp.runWith H C s).map (fun r => ((r.1,r.2.1.publicLog),r.2)) := by sorry
