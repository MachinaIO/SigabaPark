import Definitions.Def_Foundations_ThresholdGSNativeSimulator

open Foundations Foundations.ThresholdGSNativeSimulator
open SigabaNeo Cslib ROM DLog ChaumPedersen SigmaProtocol FiatShamirROMProgramming
open ThresholdGSProofStore ROMProofQueryGame

theorem solution (P : ZpParams) (p : SigmaProtocol.Params) (t B m n : ℕ) (pw x : Word) (s : ROM.State)
    (hm : s.table.length≤m) (hl : p.chalLen≤n) (hx : x.length≤n) (ht : (tableWord s.table).length≤n)
    (hi : (encodeTuple [pw,stateWord s,x]).length≤B) :
    Simulator.step (simulator P p t B m n).oracle pw x (stateWord s) =
      (ROM.hash ⟨FiatShamirROMChaumPedersen.capacity P,p.chalLen⟩ true x s).map (fun r => (r.1,stateWord r.2)) := by
  exact Foundations.ThresholdGSNativeSimulator.oracle P p t B m n pw x s hm hl hx ht hi
