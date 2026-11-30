import Definitions.Def_Foundations_ThresholdGapFresh

open Foundations
open Foundations.ThresholdGapFresh
open SigabaNeo Threshold
open GenericThresholdSig (Word valid ok)
open GenericThresholdSig.SecurityTrace
variable (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) (B : ℕ)
open Foundations.ThresholdGapFresh

theorem solution {α : Type} (μ : PMF α) (pk m w : α → Word) (s : α → ThresholdGapGames.State) :
    μ.toOuterMeasure {a | ((s a).corrupt ∪ (s a).used (m a)).card<p.t ∧ valid b S p.n p.t B (pk a) (m a) (w a)} ≤
      ∑ j ∈ Finset.Icc 1 p.n, μ.toOuterMeasure {a | fresh p b S B (pk a) (m a) (w a) (s a) j} := by
  apply Foundations.ThresholdGapFresh.bound (μ:=μ) (pk:=pk) (m:=m) (w:=w) (s:=s) <;> assumption
