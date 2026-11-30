import Definitions.Def_Foundations_GQIDAcceptance

open SigabaNeo Cslib Foundations
open Foundations.GQIDVerifier Foundations.GQTape
open Classical

/-- The checked decision machine implements the exact GQ relation for every raw response. -/
theorem solution (P w h n e : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^w) (he : e<2^w) (hh : h≤w)
    (pw : W) (hp : pw.length=P) (y : U n) (u c z : W) (hc : c.length=h) :
    (last P w h n e).run (encodeTuple [pw,word w y,SchnorrID.vstOf (cut w u) c,z])=
      PMF.pure (encodeTuple [[decide (GQThreeChannel.Good w h e (cut w) y u c z)]]) := by
  exact Foundations.GQIDVerifier.last_run P w h n e hn hw he hh pw hp y u c z hc
