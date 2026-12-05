import Definitions.Def_Foundations_BonehFranklinAbortAudit

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.AbortAudit
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)

theorem solution (P : CP) (p : IBE.Params) (d : Ticket) (idx : ℕ) (b : Bool)
    (key : Option (S P) → Word) (enc : Option (S P) → Word → PMF Word)
    (A : Machine 3) (input : Word) (z : Word × IndexedSimulator.State P)
    (hz : z∈(A.runWith (CompletedPorts.reply P p d idx b key enc) input {}).support) :
    z.2.stopped=false ↔ clean z.2.cache z.2.native.keyed ∧ marked z.2.cache (targets b z.2.native) :=
  Foundations.BonehFranklin.AbortAudit.terminal P p d idx b key enc A input z hz
