import Definitions.Def_Foundations_ThresholdBLSChoiceKernel

open Foundations Foundations.ThresholdBLSChoiceKernel
open SigabaNeo SigabaNeo.Tape.Prog Cslib Pairing ShamirRoot ThresholdBLSSource ThresholdBLSLinear
open ThresholdBLSSelection ThresholdSpanTape ThresholdBLSStackTape ThresholdBLSStackProgram

theorem solution (i : Inputs) (c : Choice) (pk : W) (B : ℕ) (fit : (encodeTuple [c.word,pk]).length≤B)
    (hn : c.n ≤ i.owners) (hd : c.d ≤ i.cols) (hr : (ns i c).sum ≤ i.rows) (hb : c.bits.length=c.n)
    (deny : ¬ThresholdSpanSharing.accepts (i.mat c.n c.d) (ThresholdBLSSpan.rows Sigma.fst c.coalition)) :
    ∃ u : Fin i.cols → F i.P,(ThresholdBLSChoiceKernel.machine i B).M.run (encodeTuple [c.word,pk])=PMF.pure (ThresholdSpanSolverStep.output true u) ∧
      ∀ j : Row (i.counts c.n c.d),j.1∈c.coalition → i.mat c.n c.d j (1,ThresholdBLSRectangularKernel.restrict hd u)=0 := by
  exact Foundations.ThresholdBLSChoiceKernel.run i c pk B fit hn hd hr hb deny
