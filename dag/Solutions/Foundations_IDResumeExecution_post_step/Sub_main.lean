import Definitions.Def_Foundations_IDResumeExecution

open SigabaNeo Cslib Foundations Foundations.IDHostCircuit Foundations.IDResumeExecution Foundations.IDResumeLaw Foundations.IDResumeRegisters Foundations.IDResumeCircuit
open Foundations.IDRequestRoute (Arg)

/-- Compiling all source-channel continuations -/
theorem solution {h : ℕ} (i : Arg) (ch : Fin 4) (q : W) (s : IDSessionResume.State i.r h)
    (c : IDNamedFork.C h) (g : W → W → W → Prop) (hit : Bool) (ok : ValidBit g s.1.1.2 q hit)
    (cap : (packet q s c hit).length ≤ i.N) :
    ((post ch).gate i).M.run (packet q s c hit)=PMF.pure
      (let a := IDSessionResume.next g ch q s c;encodeTuple [a.1,word a.2]) := by
  exact execution i ch q s c g hit ok cap
