import Definitions.Def_Foundations_SealedTagFreshSecurity

open Foundations
open SigabaNeo Cslib SealedTagFreshMachine
open Foundations.SealedTagFreshSecurity

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (t n : ℕ)
    (quota : ∀ A : Machine 1, WinBits p.secBits A.cost (prob (EtM.OneTime.forge p I A) (·=true)))
    (choices : PMF (ℕ × W))
    (fits : ∀ z ∈ choices.support, z.1≤n ∧ z.2.length=z.1+t ∧ z.1+t≤n) :
    WinBits p.secBits (budget p n t)
      (prob (choices.bind (fun z => (uniformWord p.keyLen).bind fun k => fresh p I k z.1 n z.2)) (·=true)) := by
  exact SealedTagFreshSecurity.maximum p I t n quota choices fits
