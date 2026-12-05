import Definitions.Def_Foundations_ThresholdVESSFullTape

/-! Deterministic matrix tape for recomputing every Fiat–Shamir scalar slot
from a returned challenge and the response words of the dealer proof. -/
namespace Foundations.ThresholdVESSResponseTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib PrimeShamirWords PrimeShamirTape
variable {q K : ℕ} [NeZero q]
noncomputable def calculate (b : ℕ) (fs : List (Form q K)) :=
  sampler b (b+b*K) 0 (fs.map (coeffs b b))

theorem execution (b : ℕ) (hb : 2*q≤2^b) (fs : List (Form q K)) (u v : List Bool)
    (hu : u.length=b) (hv : v.length=b*K) :
    (calculate b fs).run (u++v)=PMF.pure (output b fs (val u : ℕ) (LinearSigma.unpack q b K v)) := by
  have len : (u++v).length=b+b*K := by simp [hu,hv]
  have h := law hb (fs.map (coeffs b b)) (u++v) 0 (by omega)
  rw [len,BitString.uniformList_zero,PMF.pure_map,List.append_nil] at h
  rw [calculate,h]
  apply congrArg PMF.pure
  simp only [value,output,List.map_map,Function.comp_apply]
  congr 1
  apply List.map_congr_left;intro c _
  simp only [Function.comp_apply,coeffs]
  rw [row_score _ _ _ (by simp) len,append_score _ _ _ _ (by simp [hu]),show score (powers b c.1) u=_ from hu ▸ powers_score u c.1,chunks_score _ _ _ _ hv]
  rfl

theorem cost (b : ℕ) (fs : List (Form q K)) :
    (calculate b fs).cost≤1000000000000000000*(b+b*K+work b (b+b*K) fs.length 0+10)^3 := by
  simpa [calculate] using PrimeShamirTape.cost b (b+b*K) 0 (fs.map (coeffs b b))

end Foundations.ThresholdVESSResponseTape
