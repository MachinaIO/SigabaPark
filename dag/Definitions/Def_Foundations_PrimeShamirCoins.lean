import Definitions.Def_Foundations_PrimeShamir
import Definitions.Def_Foundations_LinearSigma_Plumbing
import CslibFrontier.Languages.Probabilistic.UniformNat
import Cslib.Probability.StatisticalDistance

/-! Bounded fair-bit implementation of the Shamir randomness source. One
binary integer reduced modulo q^k supplies all k coefficients in base q.
For arbitrary q and security parameter s the entire unauthorized view has
statistical distance at most 2^(-s) between secrets. The tape bound is for
generating the binary seed. -/
namespace Foundations.PrimeShamirCoins
open Cslib Cslib.Crypto.Protocols.SecretSharing Cslib.Probability.PMF SigabaNeo
open SigabaNeo.Lattices.Algo

variable {q N : ℕ} [Fact q.Prime]

noncomputable def digits (q k : ℕ) [NeZero q] : ZMod (q^k) ≃ (Fin k → ZMod q) :=
  (ZMod.finEquiv (q^k)).toEquiv.symm.trans (finFunctionFinEquiv.symm.trans
    (Equiv.piCongrRight fun _ => (ZMod.finEquiv q).toEquiv))

def width (q k s : ℕ) := q.size*k+s+1

noncomputable def seed (q k s : ℕ) := LinearSigma.Generic.bits (width q k s)

noncomputable def decode (q k : ℕ) [NeZero q] (w : List Bool) := digits q k (val w)

noncomputable def coins (q k s : ℕ) [NeZero q] := ((seed q k s).run []).map (decode q k)

theorem seed_cost : ∃ C : ℕ, ∀ q k s, (seed q k s).cost ≤ C*(width q k s+1)^4 :=
  ⟨TDFExchange.routeK,fun _ _ _ => LinearSigma.Generic.bits_cost _⟩

theorem coins_distance (q k s : ℕ) [NeZero q] :
    dist (coins q k s) (uniformOfFintype (Fin k → ZMod q)) ≤ (q:ℝ)^k/2^(width q k s) := by
  let b := width q k s
  let m := q^k
  let μ := (uniformOfFintype (Fin (2^b))).map fun x => (x.val : ZMod m)
  have he : coins q k s = μ.map (digits q k) := by
    unfold coins seed
    rw [LinearSigma.Generic.bits_run]
    change (BitString.uniformList b).map ((digits q k) ∘ (Nat.cast : ℕ → ZMod m) ∘ val) = _
    rw [← PMF.map_comp,← PMF.map_comp,DHM.map_val_uniformList]
    simp [μ,PMF.map_comp,Function.comp_def]
  rw [he,← uniformOfFintype_map_equiv (digits q k)]
  exact (dist_map_le _ _ _).trans (by
    simpa [μ,m,Nat.cast_pow] using dist_map_natCast_uniformOfFintype_le_div (2^b) m)

noncomputable def view (p : Shamir.Params (ZMod q) (Fin N)) (s : ℕ) (J : Finset (Fin N)) (a : ZMod q) :=
  (coins q p.threshold s).map fun r => fun j : J => Shamir.share p r a j

theorem privacy (p : Shamir.Params (ZMod q) (Fin N)) (s : ℕ) (J : Finset (Fin N))
    (hj : ¬Shamir.authorized p J) (a b : ZMod q) :
    dist (view p s J a) (view p s J b) ≤ 1/(2:ℝ)^s := by
  let V := fun (v : ZMod q) (r : Shamir.Randomness p) (j : J) => Shamir.share p r v j
  let U := uniformOfFintype (Shamir.Randomness p)
  have hz : U.map (V a) = U.map (V b) :=
    Shamir.view_indist_of_tailSampler p (Shamir.uniformTailSampler p) J hj a b
  let Δ := (q:ℝ)^p.threshold/2^(width q p.threshold s)
  have hd (v : ZMod q) : dist (view p s J v) (U.map (V v)) ≤ Δ :=
    (dist_map_le _ _ _).trans (coins_distance ..)
  have ht := dist_triangle (view p s J a) (U.map (V a)) (view p s J b)
  rw [hz,dist_comm (U.map (V b))] at ht
  have ha := hd a
  rw [hz] at ha
  have hnum : (q:ℝ)^p.threshold ≤ (2:ℝ)^(q.size*p.threshold) := by
    exact_mod_cast (show q^p.threshold ≤ 2^(q.size*p.threshold) by
      rw [pow_mul];exact Nat.pow_le_pow_left (Nat.lt_size_self q).le _)
  have hb := hd b
  have he : Δ+Δ ≤ 1/(2:ℝ)^s := by
    dsimp [Δ,width]
    rw [pow_succ,pow_add]
    field_simp
    linarith
  linarith

end Foundations.PrimeShamirCoins
