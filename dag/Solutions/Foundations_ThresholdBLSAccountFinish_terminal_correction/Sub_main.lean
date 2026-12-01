import Definitions.Def_Foundations_ThresholdBLSAccountFinish

open Foundations
open Foundations.ThresholdBLSAccountFinish
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear ShamirRoot
open Cascade.PacketRoute Cascade.PacketChain
open ThresholdBLSAccountWires
variable (P : Certified.Params) (N : ℕ)

theorem solution (B : ℕ) (a : Fin N → F P) (v : Fin N) (J : Finset (Fin N))
    (t : ℕ) (h : F P) (m sig view : W)
    (ok : ThresholdBLSAccountable.accepts P (fun j => BLSAggregateROM.key P (scalar P (a j))) h t J sig)
    (included : v∈J) :
    let raw := encodeTuple [m,List.ofFn (fun i => decide (i∈J)),sig]
    let st := encodeTuple [[],SubsetSumVerifyTape.weights (ThresholdBLSExtractTape.w P) (ThresholdBLSFraming.leak P v a),view]
    let packet := encodeTuple [encode P h,encodeTuple [raw,st]]
    packet.length≤B → (tail P N B).M.run packet=PMF.pure (encodeTuple [m,sign P (a v) h]) := by
  apply Foundations.ThresholdBLSAccountFinish.tail_run <;> assumption
