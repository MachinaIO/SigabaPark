import Definitions.Def_Foundations_ProximityComparison
import Definitions.Def_Foundations_FiniteDist
import CslibFrontier.Probability.StatisticalDistance.Product

/-! # Binary PRF blocks as prime-field masks for Figure 4.17
A W-bit integer is reduced modulo p². Its quotient and remainder on division
by p form the two masks. This charges the exact modulo-remainder bound once
per fresh label and propagates it to each party's joint transcript. -/
namespace Foundations.ProximityComparison.Mask
open Cslib Probability.PMF

noncomputable def pair (p : ℕ) [Fact p.Prime] : ZMod (p*p) ≃ ZMod p × ZMod p :=
  (ZMod.finEquiv (p*p)).toEquiv.symm.trans (finProdFinEquiv.symm.trans
    ((ZMod.finEquiv p).toEquiv.prodCongr (ZMod.finEquiv p).toEquiv))

noncomputable def error (p width : ℕ) : ℝ := ((2^width % (p*p) : ℕ) : ℝ)/(2:ℝ)^width

noncomputable def residue (p width : ℕ) [Fact p.Prime] : PMF (ZMod (p*p)) :=
  (uniformOfFintype (Fin (2^width))).map fun x => (x.val : ZMod (p*p))

noncomputable def keys (p width : ℕ) [Fact p.Prime] := (residue p width).map (pair p)

theorem keys_distance (p width : ℕ) [Fact p.Prime] :
    dist (keys p width) (uniformOfFintype (ZMod p × ZMod p)) ≤ error p width := by
  rw [← uniformOfFintype_map_equiv (pair p)]
  apply (dist_map_le (residue p width) _ (pair p)).trans
  simpa only [residue,error,Nat.cast_pow,Nat.cast_ofNat] using dist_map_natCast_uniformOfFintype_le (2^width) (p*p)

noncomputable def coins (p width : ℕ) [Fact p.Prime] : PMF (Coins p) :=
  (keys p width).bind fun k => (uniformOfFintype (ZMod p)).map fun r => (r,k)

theorem coins_distance (p width : ℕ) [Fact p.Prime] : dist (coins p width) (U p) ≤ error p width := by
  let K := fun k : ZMod p × ZMod p => (uniformOfFintype (ZMod p)).map fun r => (r,k)
  have hun : (uniformOfFintype (ZMod p × ZMod p)).bind K = U p := by
    rw [show K = (fun k => (uniformOfFintype (ZMod p)).map fun r => (r,k)) from rfl,
      uniformOfFintype_bind_map]
    exact uniformOfFintype_map_equiv (Equiv.prodComm _ _)
  rw [← hun]
  exact (dist_bind_le _ _ K).trans (keys_distance p width)

noncomputable def rounds (p width t : ℕ) [Fact p.Prime] : PMF (Fin t → Coins p) := pi fun _ => coins p width

theorem rounds_distance (p width t : ℕ) [Fact p.Prime] :
    dist (rounds p width t) (uniformOfFintype (Fin t → Coins p)) ≤ t*error p width := by
  rw [← pi_uniformOfFintype]
  apply (dist_pi_le_sum (fun _ : Fin t => coins p width) (fun _ => U p)).trans
  simpa using mul_le_mul_of_nonneg_left (coins_distance p width) (Nat.cast_nonneg t : (0:ℝ) ≤ t)

theorem server_distance (p width t : ℕ) [Fact p.Prime] (a b : Fin t → ZMod p) :
    dist ((rounds p width t).map (fun c i => server (a i) (b i) (c i)))
      (uniformOfFintype (Fin t → Coins p)) ≤ t*error p width := by
  rw [← fresh_server p t a b]
  exact (dist_map_le _ _ _).trans (rounds_distance p width t)

theorem alice_distance (p width t : ℕ) [Fact p.Prime] (a b b' : Fin t → ZMod p)
    (h : ∀ i, a i = b i ↔ a i = b' i) :
    dist ((rounds p width t).map fun c i => alice (a i) (b i) (c i))
      ((rounds p width t).map fun c i => alice (a i) (b' i) (c i)) ≤ 2*(t*error p width) := by
  let V := fun (b : Fin t → ZMod p) (c : Fin t → Coins p) i => alice (a i) (b i) (c i)
  let D := rounds p width t
  let U' := uniformOfFintype (Fin t → Coins p)
  have hb (v) : dist (D.map (V v)) (U'.map (V v)) ≤ t*error p width :=
    (dist_map_le _ _ _).trans (rounds_distance p width t)
  have he : U'.map (V b) = U'.map (V b') := fresh_alice p t a b b' h
  have ht := dist_triangle (D.map (V b)) (U'.map (V b)) (D.map (V b'))
  rw [he,dist_comm (U'.map (V b'))] at ht
  have h₁ := hb b
  rw [he] at h₁
  change dist (D.map (V b)) (D.map (V b')) ≤ _
  linarith [hb b']

end Foundations.ProximityComparison.Mask
