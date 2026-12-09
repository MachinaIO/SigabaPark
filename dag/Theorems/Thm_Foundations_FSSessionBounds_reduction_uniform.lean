import Definitions.Def_Foundations_FSSessionBounds

open Foundations SigabaNeo Cslib
open Foundations.FSSessionBounds Foundations.ROM Foundations.FSHistorySound Foundations.FiatShamirROMSound
open scoped ENNReal

theorem Foundations.FSSessionBounds.reduction_uniform  (h : ROM.Params) (A : Machine 1) (x q c : Word) (hq : q.length≤h.maxInput) (hc : c.length≤h.outLen)
    (r : Candidate × ROM.State) (mem : r ∈ (execution h A x).support) :
    ∀ w ∈ FSSessionReplyTape.fields q c r.1, w.length ≤ room h A := by sorry
