import Definitions.Def_Foundations_ThresholdBLSRuntimeGroups

open Foundations Foundations.ThresholdBLSRuntimeGroups
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP NumberKit GGMHM

theorem solution (w cap : ℕ) (xs : List Word) (pad : Word) (hw : ∀ x∈xs,x.length=w)
    (hn : xs.length≤cap) (hd : (xs.flatten++pad).length≤cap*w) :
    (ThresholdBLSVictimPrefix.machine cap w).run
      (encodeTuple [List.replicate xs.length false,List.replicate w false,xs.flatten++pad])=PMF.pure xs.flatten := by
  exact Foundations.ThresholdBLSRuntimeGroups.flat w cap xs pad hw hn hd
