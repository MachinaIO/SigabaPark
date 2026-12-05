import Definitions.Def_Foundations_ThresholdAccountTrace

open Foundations
open Foundations.ThresholdAccountTrace
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM Threshold
open GenericThresholdSig (Word ok valid bad signature)
open GenericThresholdSig.SecurityTrace (rows extract rows_valid)
open Foundations.ThresholdAccountTrace

theorem solution (B : ℕ) : (machine B).Deterministic ∧ (machine B).cost≤KM*(100*(B+1))^2 := by
  apply Foundations.ThresholdAccountTrace.resources (B:=B) <;> assumption
