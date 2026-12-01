import Definitions.Def_Foundations_ThresholdBLSStackTape

open Foundations Foundations.ThresholdBLSStackTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot
open MerkleBounds

theorem Foundations.ThresholdBLSStackTape.saved_packet_cost {ι : Type} {z : ι → ℕ} (b : ι → ℕ) (x : ι → Term) (m : ι → ℕ → Stage) (hb : Poly z b)
    (hx : Poly z (fun i => (x i).weight))
    (hm : ∀ L : ι → ℕ, Poly z L → Poly z (fun i => (m i (L i)).bound)) :
    Poly z (fun i => (call (b i) (x i) (m i)).bound) := by
  sorry
