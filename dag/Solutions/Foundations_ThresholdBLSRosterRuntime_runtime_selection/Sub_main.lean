import Definitions.Def_Foundations_ThresholdBLSRosterRuntime

open Foundations
open Foundations.ThresholdBLSRosterRuntime
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSSource
open ThresholdBLSTwistPorts (pointSize point_len)
open SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cascade.PacketChain ShamirRoot
open ThresholdBLSRosterDraw (draw)
variable (P : Certified.Params) (n : ℕ)

theorem solution (B : ℕ) (c : Choice) (pk : W) (r : Fin n → F P) (hk : pk.length=pointSize P)
    (hn : c.bits.length≤n) (h : (encodeTuple [c.word,draw P n pk r]).length≤B) :
    (install P n B).M.run (encodeTuple [c.word,draw P n pk r])=PMF.pure (record P n c pk r) := by
  apply Foundations.ThresholdBLSRosterRuntime.install_run <;> assumption
