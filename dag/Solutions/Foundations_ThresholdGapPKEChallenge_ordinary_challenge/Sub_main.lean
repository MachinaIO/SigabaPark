import Definitions.Def_Foundations_ThresholdGapPKEChallenge

open Foundations
open Foundations.ThresholdGapPKEChallenge
open SigabaNeo Cslib Threshold
open GenericThresholdDec (words sp)
open ThresholdGapPKEPort GenericThresholdDecC GenericThresholdDecC.Adaptive
open Foundations.ThresholdGapPKEChallenge

theorem solution (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (L : Finset ℕ) (pk m d : Word) (O : Host (List Word)) :
    ProbOracleComp.runWith O (challenge p b S E k j L pk m d) [] =
      (encrypt p b S E k j L pk m d O [] []).map (fun r => ((r.1,r.2.1),r.2.2)) := by
  apply Foundations.ThresholdGapPKEChallenge.challenge_run (p:=p) (b:=b) (S:=S) (E:=E) (k:=k) (j:=j) (L:=L) (pk:=pk) (m:=m) (d:=d) (O:=O) <;> assumption
