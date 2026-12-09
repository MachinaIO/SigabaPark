import Definitions.Def_Foundations_ThresholdBLSRosterMarginal

open Foundations
open Foundations.ThresholdBLSRosterMarginal
open SigabaNeo Cslib Pairing ThresholdBLSLinear Probability.PMF
variable {S : Type} [Fintype S] [Nonempty S]
variable (P : Certified.Params) (c : ThresholdBLSSource.Choice) (v : Fin c.n) {N : ℕ} (hn : c.n≤N)

theorem solution {Y : Type} (test : (Fin c.n → F P) → PMF Y) :
    (BLSGroupROM.uniformScalar P).bind (fun k => (uniformOfFintype (Fin N → F P)).bind
      (fun r => test (ThresholdBLSRosterView.keys P c v hn (ThresholdBLSSecurity.field P k) r)))=
    (uniformOfFintype (Fin c.n → F P)).bind test := by
  apply Foundations.ThresholdBLSRosterMarginal.roster <;> assumption
