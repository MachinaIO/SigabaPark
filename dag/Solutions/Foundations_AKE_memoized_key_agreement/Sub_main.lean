import Definitions.Def_Foundations_AKEMemoizedKeys

open Foundations
open SigabaNeo Cslib
open AKEMemoizedKeys

theorem solution (p : ROM.Params) (x y : W) (s : ROM.State) (eq : x=y) (fits : x.length≤p.maxInput) :
    both p x y s=(ROM.hash p false x s).map (fun a => (a.1,a.1,ROM.record false a.2 x)) := by
  exact AKEMemoizedKeys.agree p x y s eq fits
