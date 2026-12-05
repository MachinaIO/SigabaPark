import Definitions.Def_Foundations_ThresholdBLSCandidatePad

open Foundations
open Foundations.ThresholdBLSCandidatePad
open SigabaNeo Cslib GlueP Cascade.PacketRoute Cascade.PacketChain ShamirRoot Yao.PrepWriter

theorem solution {n cap : ℕ} (hn : n≤cap) (B : ℕ) (m sig : Word) (J : Finset (Fin n))
    (h : (encodeTuple [m,List.ofFn (fun i : Fin n => decide (i∈J)),sig]).length≤B) :
    (machine cap B).M.run (encodeTuple [m,List.ofFn (fun i : Fin n => decide (i∈J)),sig])=PMF.pure
      (encodeTuple [m,List.ofFn (fun i : Fin cap => decide (i∈J.map (Fin.castLEEmb hn))),sig]) := by
  apply Foundations.ThresholdBLSCandidatePad.embedding <;> assumption
