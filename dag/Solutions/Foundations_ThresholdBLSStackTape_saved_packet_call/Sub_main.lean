import Definitions.Def_Foundations_ThresholdBLSStackTape

open Foundations Foundations.ThresholdBLSStackTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot

theorem solution {α : Type} (B : ℕ) (x : Term) (m : ℕ → Stage) (s : State) (μ : PMF α) (out : α → ThresholdBLSStackTape.Word)
    (hb : (store s).length≤B) (run : ∀ L,(encodeTuple (x.value s::rest s)).length≤L →
      (m L).M.run (x.value s)=μ.map out) :
    (call B x m).M.run (store s)=μ.map (fun a => store (push (out a) s)) := by
  exact Foundations.ThresholdBLSStackTape.call_run B x m s μ out hb run
