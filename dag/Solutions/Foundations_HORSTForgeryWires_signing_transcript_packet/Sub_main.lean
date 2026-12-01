import Definitions.Def_Foundations_HORSTForgeryWires

open Foundations Foundations.HORSTForgeryWires SigabaNeo Turing Foundations.TDFExchange
open Foundations.HORSTChallengeOpenings (W)

theorem solution (B : ℕ) (m k xs ys r : W) (h : ∀ v∈[m,k,xs,ys,r],v.length≤B) :
    (router (pack B).block).run (encodeTuple [m,k,xs,ys,r])=PMF.pure (encodeTuple [encodeTuple [m,k,xs,ys],r,m]) := by
  exact Foundations.HORSTForgeryWires.packLaw B m k xs ys r h
