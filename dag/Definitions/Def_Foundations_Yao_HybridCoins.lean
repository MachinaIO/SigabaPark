import Definitions.Def_Foundations_Yao_ReductionPrefix
import CslibFrontier.Probability.PMF.Uniform

/-! The randomness needed by a one-shot hybrid consists of honest wire coins and
independent words indexed by the wire and distinct gate points. Encoding collisions
share an entry, even when the gate count exceeds the range of the gate identifier. -/

namespace Foundations.Yao.HybridCoins
open SigabaNeo Garbling Cslib

abbrev Point (ι : ℕ) := Fin (ι+3) → Bool
abbrev Word (κ : ℕ) := Fin (κ+1) → Bool

def points (g ι : ℕ) : Finset (Point ι) :=
  Finset.univ.image (fun t : Fin g × Bool × Bool × Bool =>
    PRF.wordFun (ι+3) (pt ι t.1 t.2.1 t.2.2.1 t.2.2.2))

theorem mem_points {g ι j : ℕ} (hj : j < g) (a b d : Bool) :
    PRF.wordFun (ι+3) (pt ι j a b d) ∈ points g ι :=
  Finset.mem_image.mpr ⟨(⟨j,hj⟩,a,b,d),Finset.mem_univ _,rfl⟩

theorem card_points (g ι : ℕ) : (points g ι).card ≤ 8*g := by
  apply Finset.card_image_le.trans
  simp [Fintype.card_prod]
  omega

abbrev Key (p : Params) (ι : ℕ) := Fin (nW p) × ↥(points p.gates ι)
abbrev Bank (p : Params) (ι κ : ℕ) := Key p ι → Word κ

theorem bitCount_le (p : Params) (ι κ : ℕ) :
    Fintype.card (Key p ι) * (κ+1) ≤ nW p*(8*p.gates)*(κ+1) := by
  simp only [Key,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_points ..))

def restrictRF {p : Params} {ι κ : ℕ} (R : Fin (nW p) → Fn ι κ) : Bank p ι κ :=
  fun i => R i.1 i.2.val

def extendRF {p : Params} {ι κ : ℕ} (B : Bank p ι κ) : Fin (nW p) → Fn ι κ :=
  fun w y => if hy : y ∈ points p.gates ι then B (w,⟨y,hy⟩) else fun _ => false

theorem uniform_restrict (p : Params) (ι κ : ℕ) :
    (unif (Fin (nW p) → Fn ι κ)).map restrictRF = unif (Bank p ι κ) := by
  let e : Key p ι ↪ Fin (nW p) × Point ι :=
    ⟨fun i => (i.1,i.2.val), fun a b he => by
      apply Prod.ext
      · exact congrArg (fun t : Fin (nW p) × Point ι => t.1) he
      · exact Subtype.ext (congrArg (fun t : Fin (nW p) × Point ι => t.2) he)⟩
  let unc := (Equiv.curry (Fin (nW p)) (Point ι) (Word κ)).symm
  have h := Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := Word κ) e
  change (unif _).map ((fun (f : Fin (nW p) × Point ι → Word κ) i => f (e i)) ∘ unc) = _
  rw [← PMF.map_comp,Probability.PMF.uniformOfFintype_map_equiv]
  exact h

theorem view_restrict (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (hg : f.gates.length = p.gates) (v : ℕ → Bool) (i : ℕ)
    (h : List Bool → List Bool) (ρ : Rand p κ) (R : Fin (nW p) → Fn ι κ) :
    stepView p ι κ F f v i h (ρ,extendRF (restrictRF R)) = stepView p ι κ F f v i h (ρ,R) := by
  unfold stepView viewW
  congr 2
  apply congrArg (garbledF f)
  apply tables_congr
  intro j hj a b
  simp only [Nat.zero_add]
  have hm (w : ℕ) (u side : Bool) :
      maskS F v i h (ρ,extendRF (restrictRF R)) w u (pt ι j a b side) =
      maskS F v i h (ρ,R) w u (pt ι j a b side) := by
    have hx := mem_points (hg ▸ hj) a b side (ι := ι)
    by_cases hw : w < nW p <;>
      simp [maskS,maskH,rfW,rfOf,hw,extendRF,restrictRF,hx]
  simp only [row,hm]

/-- Exact answer law using at most eight ideal words per gate per wire. -/
theorem stepAns_compact (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (hg : f.gates.length = p.gates) (v : ℕ → Bool) (i : ℕ)
    (h : List Bool → List Bool) :
    stepAns p ι κ F f v i h = (unif (Rand p κ)).bind fun ρ =>
      (unif (Bank p ι κ)).map fun B => stepView p ι κ F f v i h (ρ,extendRF B) := by
  unfold stepAns
  rw [unif_prod_map]
  congr 1
  funext ρ
  rw [← uniform_restrict p ι κ,PMF.map_comp]
  congr 1
  funext R
  exact (view_restrict p ι κ F f hg v i h ρ R).symm

end Foundations.Yao.HybridCoins
