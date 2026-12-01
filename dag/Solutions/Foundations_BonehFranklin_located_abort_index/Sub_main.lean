import Definitions.Def_Foundations_BonehFranklinLocatedAbort

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.LocatedAbort
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open CompletedPorts (S)

theorem solution (P : CP) (p : IBE.Params) (d : Ticket) (idx : ℕ) (b : Bool)
    (key : Option (S P) → Word) (enc : Option (S P) → Word → PMF Word)
    (A : Machine 3) (input : Word) (z : Word × IndexedSimulator.State P)
    (hz : z∈(A.runWith (CompletedPorts.reply P p d idx b key enc) input {}).support)
    (i : Word) (chosen : z.2.native.targets[if b then 1 else 0]?=some i) :
    z.2.stopped=false ↔ (history z.2.cache)[idx]?=some i :=
  Foundations.BonehFranklin.LocatedAbort.located P p d idx b key enc A input z hz i chosen
