import Definitions.Def_Foundations_FSReplayBridge

open Foundations SigabaNeo Cslib
open Foundations.ROM Foundations.FSSignatureReplay Foundations.FSReplayBridge Cslib.OracleComp
open scoped ENNReal

theorem Foundations.FSReplayBridge.reduction_uniform (ps : Signature.Params) (p : SigmaProtocol.Params) (cap : ℕ) (D : PMF (Sample p))
    (A : Machine 2) (input : Word) :
    (A.runWith (FSEavesdropSigning.eavesdrop p ⟨cap,p.chalLen⟩ ps (D.map words)) input ([],empty)).map
      (Prod.map id forget) =
    (A.runWith (fun q => interpret (FSClockedReplay.freshHost ps p D) (FSClockedReplay.ask p cap q.1 q.2))
      input ([],[])).map (Prod.map id erase) := by sorry
