import Definitions.Def_Foundations_SigmaShares

open SigabaNeo Foundations Cslib SigabaNeo.Lattices.Algo
open Foundations.SigmaShares
open Foundations.ShamirRoot

/-- Shared-challenge AND and XOR-share OR machines that route the original packets to the component machines and combine their verdicts. -/
theorem solution (u v h : ℕ) (M N : Machine) (x y c d : Wd)
    (hx : x.length=u) (hy : y.length=v) (hc : c.length=h) (hd : d.length=h)
    (a b : Bool) (hl : M.run (request x d)=PMF.pure (result a))
    (hr : N.run (request y (OTP.xorWord c d))=PMF.pure (result b)) :
    (seq (orStage u v h 3 3 M N) verdict).M.run (encodeTuple [x,y,c,d])=PMF.pure (result (a && b)) := by
  exact Foundations.SigmaShares.or_verify u v h M N x y c d hx hy hc hd a b hl hr
