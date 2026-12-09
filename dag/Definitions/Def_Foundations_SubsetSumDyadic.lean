import Definitions.Def_Foundations_SubsetSumUnits
import Definitions.Def_Foundations_FiniteDist

/-! Joint finite sampling for the subset-sum decoder in §3.7.2. One uniform
integer modulo (n+1)q supplies both nonbinary choices. The decoder reuses
this draw for its entire list, so its approximation error is paid once. -/
namespace Foundations.SubsetSumDyadic
open Cslib Cslib.Probability.PMF Cslib.Crypto Cslib.Crypto.GoldreichLevin
open SubsetSumProjection SubsetSumDecoder SubsetSumUnits
open scoped BigOperators
variable {n q : ℕ} [NeZero q] {Ω : Type} [Fintype Ω]

def modulus (n q : ℕ) := (n+1)*q
instance (n q : ℕ) [NeZero q] : NeZero (modulus n q) := ⟨Nat.mul_ne_zero (by omega) (NeZero.ne q)⟩
def split (n q : ℕ) [NeZero q] : ZMod (modulus n q) ≃ Fin (n+1) × ZMod q :=
  (ZMod.finEquiv _).symm.toEquiv |>.trans (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv q).toEquiv))
noncomputable def residue (n q t : ℕ) :=
  (uniformOfFintype (Fin (2^t))).map (fun u => (u.val : ZMod (modulus n q)))
noncomputable def bias (n q t : ℕ) : ℝ := (2^t % modulus n q : ℕ)/(2:ℝ)^t
noncomputable def extra (ρ : PMF Ω) (pair : Fin (n+1) × ZMod q) :=
  (uniformOfFintype Bool).bind (fun b => ρ.map fun u => (pair.1,b,pair.2,u))
noncomputable def draw (n q t : ℕ) [NeZero q] (ρ : PMF Ω) := ((residue n q t).map (split n q)).bind (extra ρ)

theorem exact_draw (ρ : PMF Ω) : ((uniformOfFintype (ZMod (modulus n q))).map (split n q)).bind (extra ρ) =
    coins n q ρ := by
  rw [uniformOfFintype_map_equiv,← uniformOfFintype_prod,PMF.bind_bind]
  unfold coins
  congr 1
  funext j
  rw [PMF.bind_map]
  change (uniformOfFintype (ZMod q)).bind (fun z => (uniformOfFintype Bool).bind (fun b => ρ.map (fun u => (j,b,z,u)))) = _
  rw [PMF.bind_comm]

theorem variation (t : ℕ) (ρ : PMF Ω) : dist (draw n q t ρ) (coins n q ρ) ≤ bias n q t := by
  rw [draw,←exact_draw]
  apply (dist_bind_le ..).trans
  apply (dist_map_le ..).trans
  simpa [residue,bias] using dist_map_natCast_uniformOfFintype_le (2^t) (modulus n q)

noncomputable def experiment (C : PMF (Coins n q Ω)) (D : Ω → Instance n q → Bool) (k : ℕ) (a : Weights n q) :=
  inversionExperiment (uniformOfFintype (BitString n)) (BitString.SubsetSum.hash a)
    (invertSigned (BitString.SubsetSum.hash a) (pred D a) (fun _ => C) k)

theorem share (C : PMF (Coins n q Ω)) (D : Ω → Instance n q → Bool) (k : ℕ) (a : Weights n q) :
    experiment C D k a = C.bind (fun c => experiment (PMF.pure c) D k a) := by
  unfold experiment invertSigned invert
  simp only [Cslib.Probability.PMF.monad_bind_eq_bind,PMF.pure_bind,inversionExperiment_bind]
  rw [PMF.bind_comm]

theorem inversion_dyadic (hq : SmallUnits n q) (ρ : PMF Ω) (D : Ω → Instance n q → Bool)
    (δ : ℝ) (hδ : 0<δ) (k t : ℕ) (hk : 0<k) (hs : (n:ℝ) ≤ 2*(δ/2)^2*(2^k-1 : ℕ)) :
    (|gap ρ D|/(2*(n+1))-δ)/8 - bias n q t ≤
      𝔼 a : Weights n q, (experiment (draw n q t ρ) D k a true).toReal := by
  have per (a : Weights n q) : success ρ D k a - bias n q t ≤ (experiment (draw n q t ρ) D k a true).toReal := by
    change (experiment (coins n q ρ) D k a true).toReal - _ ≤ _
    rw [share (coins ..),share (draw ..)]
    have h := (abs_bind_apply_toReal_sub_le_dist (draw n q t ρ) (coins n q ρ) (fun c => experiment (PMF.pure c) D k a) true).trans (variation t ρ)
    linarith [(abs_le.mp h).1]
  have h := Finset.expect_le_expect (s := Finset.univ) (fun a _ => per a)
  rw [Finset.expect_sub_distrib,Fintype.expect_const] at h
  linarith [inversion_general hq ρ D δ hδ k hk hs]
end Foundations.SubsetSumDyadic
