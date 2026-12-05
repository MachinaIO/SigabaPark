import Definitions.Def_Foundations_Impl_Okamoto_Linear
import Definitions.Def_Foundations_DH_Machines

/-! # Independent bounded-coin scalar draws for a linear Sigma protocol -/
namespace Foundations.LinearSigma
open SigabaNeo Cslib SigabaNeo.Lattices.Algo
open scoped ENNReal

def unpack (q t : ℕ) : (n : ℕ) → List Bool → Fin n → ZMod q
  | 0, _ => Fin.elim0
  | n+1,w => Fin.cons (val (w.take t) : ℕ) (unpack q t n (w.drop t))

noncomputable def draws (q t : ℕ) : (n : ℕ) → PMF (Fin n → ZMod q)
  | 0 => PMF.pure Fin.elim0
  | n+1 => (draw q t).bind fun a => (draws q t n).map (Fin.cons a)

theorem unpack_uniform (q t n : ℕ) : (BitString.uniformList (t*n)).map (unpack q t n) = draws q t n := by
  induction n with
  | zero => simp [draws,unpack]
  | succ n ih =>
    rw [show t*(n+1) = t+t*n by ring,BitString.uniformList_add,PMF.map_bind]
    have scalar : (BitString.uniformList t).map (fun w => (val w : ZMod q)) = draw q t := by
      change (BitString.uniformList t).map ((fun a : ℕ => (a : ZMod q)) ∘ val) = _
      rw [← PMF.map_comp,DHM.map_val_uniformList,PMF.map_comp]; rfl
    rw [draws,← scalar,PMF.bind_map]
    apply Schnorr.bind_congr_on_support
    intro w hw
    have len := BitString.length_of_mem_support_uniformList hw
    rw [PMF.map_comp,← ih]; simp only [Function.comp_apply,PMF.map_comp]
    congr 1
    funext rest
    simp [Function.comp_def,unpack,← len]

private theorem integrate {A B : Type} (μ : PMF A) (f g : A → PMF B) (E : Set B)
    (ε : ℝ≥0∞) (h : ∀ a, (f a).toOuterMeasure E ≤ (g a).toOuterMeasure E + ε) :
    (μ.bind f).toOuterMeasure E ≤ (μ.bind g).toOuterMeasure E + ε := by
  simp only [PMF.toOuterMeasure_bind_apply]
  calc _ ≤ ∑' a, μ a * ((g a).toOuterMeasure E + ε) := ENNReal.tsum_le_tsum fun a => by gcongr; apply h
       _ = _ := by simp only [mul_add,ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

theorem draws_shift {q : ℕ} [NeZero q] (t n : ℕ) {B : Type} (v : Fin n → ZMod q)
    (f : (Fin n → ZMod q) → B) : SigmaProtocol.StatClose ((draws q t n).map f)
      ((draws q t n).map fun r => f (r+v)) ((n:ℝ≥0∞)*((q:ℝ≥0∞)/2^t)) := by
  induction n with
  | zero =>
    have eq (r : Fin 0 → ZMod q) : r + v = r := Subsingleton.elim _ _
    simp [eq,SigmaProtocol.StatClose]
  | succ n ih =>
    intro E
    let μ := draw q t
    let ν := draws q t n
    let ε := (q:ℝ≥0∞)/2^t
    let tail := Fin.tail v
    let F (a : ZMod q) (z : Fin n → ZMod q) := f (Fin.cons a z)
    let G (a : ZMod q) (z : Fin n → ZMod q) := F a (z+tail)
    let H (a : ZMod q) (z : Fin n → ZMod q) := G (a+v 0) z
    have first (a) := ih tail (F a) E
    have second (z : Fin n → ZMod q) := draw_shift t (v 0) (fun a => G a z) E
    have swap (K : ZMod q → (Fin n → ZMod q) → B) :
        (ν.bind fun z => μ.map fun a => K a z) = μ.bind fun a => ν.map (K a) :=
      PMF.bind_comm ν μ (fun z a => PMF.pure (K a z))
    have h₁ := integrate μ (fun a => ν.map (F a)) (fun a => ν.map (G a)) E (n*ε) fun a => (first a).1
    have h₂ := integrate μ (fun a => ν.map (G a)) (fun a => ν.map (F a)) E (n*ε) fun a => (first a).2
    have h₃ := integrate ν (fun z => μ.map fun a => G a z) (fun z => μ.map fun a => H a z) E ε fun z => (second z).1
    have h₄ := integrate ν (fun z => μ.map fun a => H a z) (fun z => μ.map fun a => G a z) E ε fun z => (second z).2
    rw [swap G,swap H] at h₃ h₄
    have eq (a : ZMod q) (z : Fin n → ZMod q) : Fin.cons a z + v = Fin.cons (a+v 0) (z+tail) := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [tail,Fin.tail]
    simp only [draws,PMF.map_bind,PMF.map_comp,Function.comp_def,eq,Nat.cast_succ,add_mul,one_mul]
    change _ ≤ (μ.bind fun a => ν.map (H a)).toOuterMeasure E + (n*ε+ε) ∧
      _ ≤ (μ.bind fun a => ν.map (F a)).toOuterMeasure E + (n*ε+ε)
    constructor
    · rw [add_comm (n*ε) ε,←add_assoc]; exact h₁.trans (add_le_add h₃ le_rfl)
    · rw [←add_assoc]; exact h₄.trans (add_le_add h₂ le_rfl)

end Foundations.LinearSigma
