import Definitions.Def_Foundations_AKEROMInputs
import Definitions.Def_Foundations_ROM

/-! # Shared random-oracle state in honest AKE5 and AKE6
For a fresh group transcript, the second role receives the entire key and
confirmation material drawn for the first. A repeated transcript accesses the
existing table entry with both invocations counted.
-/
namespace Foundations.AKEMemoizedKeys
open SigabaNeo Cslib
abbrev W := List Bool
noncomputable def both (p : ROM.Params) (first second : W) (s : ROM.State) :=
  (ROM.hash p false first s).bind fun a =>
    (ROM.hash p false second a.2).map fun b => (a.1,b.1,b.2)

theorem agree (p : ROM.Params) (x y : W) (s : ROM.State) (eq : x=y) (fits : x.length≤p.maxInput) :
    both p x y s=(ROM.hash p false x s).map (fun a => (a.1,a.1,ROM.record false a.2 x)) := by
  subst y
  unfold both
  cases h : s.table.lookup x with
  | none =>
    rw [ROM.hash_fresh p false x s fits h,PMF.bind_map,PMF.map_comp]
    change ((uniformWord p.outLen).bind _)=_
    rw [← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro k _
    change (ROM.hash p false x (ROM.program (ROM.record false s x) x k)).map _=_
    rw [ROM.hash_program _ _ _ _ _ fits,PMF.pure_map];rfl
  | some k =>
    rw [ROM.hash_hit p false x k s fits h,PMF.pure_bind,PMF.pure_map]
    have read : (ROM.record false s x).table.lookup x=some k := h
    rw [ROM.hash_hit _ _ _ _ _ fits read,PMF.pure_map]

end Foundations.AKEMemoizedKeys
