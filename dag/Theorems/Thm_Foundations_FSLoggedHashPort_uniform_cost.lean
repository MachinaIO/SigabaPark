import Definitions.Def_Foundations_FSLoggedHashPort

open Foundations
open SigabaNeo Cslib ROM SigabaNeo.Tape.Prog GGMHM GlueP
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot
open ElGamalM
open Foundations.FSLoggedHashPort

theorem Foundations.FSLoggedHashPort.uniform_cost  (b : Bool) (h : ROM.Params) (m N : ℕ) :
    (machine b h m N).M.cost≤hashBudget h m N := by
  sorry
