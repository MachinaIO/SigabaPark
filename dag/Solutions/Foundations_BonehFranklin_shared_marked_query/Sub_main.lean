import Definitions.Def_Foundations_BonehFranklinIndexedSimulator

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.IndexedSimulator
open SigabaNeo Cslib Pairing ROM

theorem solution (P : CP) (p : IBE.Params) (C : Components) (d : Ticket)
    (idx : ℕ) (b : Bool) (s : State P) (i : Word) (ok : IBE.IsId p i)
    (active : s.stopped=false) (special : s.cache.lookup i=some none) :
    oracle P p C d idx b (2,i) s=PMF.pure (d.specialBase,record P true i s) := by
  apply Foundations.BonehFranklin.IndexedSimulator.marked_query <;> assumption
