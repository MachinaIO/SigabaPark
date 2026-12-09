import Definitions.Def_Foundations_ThresholdBLSAccountWin

open Foundations
open Foundations.ThresholdBLSAccountWin
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape
open ThresholdBLSAccountMachine (capped)
variable (P : Certified.Params) {N : ℕ} {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)

theorem solution (a : Fin N → F P) (v : Fin N) (t Q B K : ℕ) (H : M → F P)
    (raw view : W) (log : List M)
    (win : ThresholdBLSFraming.won P v t a H (ThresholdBLSAccountSource.output code N raw,log))
    (hq : raw.length ≤ ThresholdBLSAccountPorts.inputCap B)
    (hk : 2*g1Width P+4*raw.length+4*(record P a v view).length+6≤K) :
    let o := ThresholdBLSAccountSource.output code N raw
    let O := BLSForgery.handler P code Q (scalar P (a v)) (scalar P ∘ H)
    ThresholdBLSAccountPorts.terminal B (g1Width P) (ThresholdBLSAccountFinish.tail P N K).M O raw
      (record P a v view) log=PMF.pure (encodeTuple [code o.1,sign P (a v) (H o.1)],([]:W),log) := by
  apply Foundations.ThresholdBLSAccountWin.terminal <;> assumption
