import Definitions.Def_Foundations_ThresholdGSProgrammablePorts

open Foundations Foundations.ThresholdGSProgrammablePorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter

theorem solution {α : Type} (B : ℕ) (M : ℕ → ShamirRoot.Stage)
    (view st q : ROM.Word) (μ : PMF α) (reply state : α → ROM.Word)
    (fit : (encodeTuple [encodeTuple [view,st],q]).length ≤ B)
    (step : ∀ c, (encodeTuple [[],st,q]).length ≤ c →
      (M c).M.run (encodeTuple [[],st,q])=μ.map (fun u => encodeTuple [reply u,state u])) :
    (simulate B M).M.run (encodeTuple [encodeTuple [view,st],q]) =
      μ.map (fun u => encodeTuple [reply u,encodeTuple [view,state u]]) := by
  exact Foundations.ThresholdGSProgrammablePorts.simulate_run B M view st q μ reply state fit step
