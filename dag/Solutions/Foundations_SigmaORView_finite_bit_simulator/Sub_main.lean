import Definitions.Def_Foundations_SigmaORView

open SigabaNeo Foundations Cslib SigabaNeo.Lattices.Algo
open Foundations.SigmaORView
open Foundations.SigmaShares

/-- A fair-bit OR transcript simulator with separate public commitments and response shares. -/
theorem solution (u v h a b j k : ℕ) (M N : Machine) (x y c : Wd)
    (hx : x.length=u) (hy : y.length=v) (hc : c.length=h)
    (μ ν : Wd → PMF (Wd × Wd))
    (ml : ∀ d,d.length=h → M.run (request x d)=(μ d).map report)
    (mr : ∀ d,d.length=h → N.run (request y d)=(ν d).map report)
    (sl : ∀ d,d.length=h → ∀ l∈(μ d).support,l.1.length=a ∧ l.2.length=j)
    (sr : ∀ d,d.length=h → ∀ r∈(ν d).support,r.1.length=b ∧ r.2.length=k) :
    (simulator u v h a b j k M N).M.run (encodeTuple [x,y,c]) = (uniformWord h).bind fun d =>
      SigmaCompose.pair (μ d) (ν (OTP.xorWord c d)) (assembled d) := by
  exact Foundations.SigmaORView.run_simulator u v h a b j k M N x y c hx hy hc μ ν ml mr sl sr
