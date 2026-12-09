import Definitions.Def_Foundations_Impl_MatrixKDF

/-! # One public hash seed for several independent KDF inputs
Boneh–Shoup Theorem 8.11. Each source can have a different distribution.
Tests may access the public seed and all the outputs jointly. -/

namespace Foundations.BatchKDF
open SigabaNeo Cslib Cslib.Probability
open scoped Cslib.Probability.PMF

variable {K S T : Type} [Fintype K] [Fintype S] [Fintype T] [Nonempty T]

noncomputable def draw (H : K → S → T) (b : Bool) (s : K) (μ : PMF S) : PMF T :=
  if b then Probability.PMF.uniformOfFintype T else μ.map (H s)

/-- Independent evaluations conditional on the *same* public seed. -/
noncomputable def batch (H : K → S → T) (b : Bool) (s : K) : List (PMF S) → PMF (List T)
  | [] => PMF.pure []
  | μ::ms => (draw H b s μ).bind fun x => (batch H b s ms).map (x :: ·)

noncomputable def experiment (seed : PMF K) (H : K → S → T) (b : Bool) (ms : List (PMF S))
    (test : K → List T → PMF Bool) :=
  seed.bind fun s => (batch H b s ms).bind (test s)

private theorem cons_experiment (seed : PMF K) (H : K → S → T) (b : Bool) (μ : PMF S)
    (ms : List (PMF S)) (test : K → List T → PMF Bool) :
    experiment seed H b (μ::ms) test =
    experiment seed H b ms (fun s xs => (draw H b s μ).bind fun x => test s (x::xs)) := by
  unfold experiment
  congr 1
  funext s
  simp only [batch,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  rw [PMF.bind_comm]

theorem advantage (seed : PMF K) (H : K → S → T) (ε : ENNReal) (hH : IsUniversalHash seed H ε)
    (he : ε ≠ ⊤) (γ : ℝ) (ms : List (PMF S))
    (hm : ∀ μ ∈ ms, ∀ x, (μ x).toReal ≤ γ) (test : K → List T → PMF Bool) :
    |((experiment seed H false ms test) true).toReal - ((experiment seed H true ms test) true).toReal| ≤
    ms.length * (Real.sqrt (Fintype.card T * (γ+ε.toReal)-1)/2) := by
  induction ms generalizing test with
  | nil => simp [experiment,batch]
  | cons μ ms ih =>
    let D := Real.sqrt (Fintype.card T * (γ+ε.toReal)-1)/2
    let mid := experiment seed H true ms
      (fun s xs => (draw H false s μ).bind fun x => test s (x::xs))
    have ht := ih (fun ν h => hm ν (List.mem_cons_of_mem _ h))
      (fun s xs => (draw H false s μ).bind fun x => test s (x::xs))
    rw [← cons_experiment] at ht
    let f (sy : K × T) :=
      (batch H true sy.1 ms).bind fun xs => test sy.1 (sy.2::xs)
    let real := seededHash seed μ H
    let ideal := seed.bind fun s => (Probability.PMF.uniformOfFintype T).map (s,·)
    have hr : mid = real.bind f := by
      dsimp [mid,experiment,real,seededHash,f]
      simp only [draw,ite_false,PMF.bind_bind,PMF.bind_map,PMF.map_bind,Function.comp_def]
      congr 1; funext s
      rw [PMF.bind_comm]
      simp [PMF.bind_map,Function.comp_def]
    have hi : experiment seed H true (μ::ms) test = ideal.bind f := by
      simp [experiment,ideal,batch,draw,f,PMF.bind_bind,PMF.bind_map,Function.comp_def]
    have h₁ := Probability.PMF.abs_bind_apply_toReal_sub_le_dist real ideal f true
    have h₂ := hH.leftover_hash he μ
    have h₃ : dist real ideal ≤ D := h₂.trans (by
      unfold D
      gcongr
      exact Probability.PMF.collisionProbability_le_of_mass_le _ (hm μ List.mem_cons_self))
    have hfinal : |(mid true).toReal - ((experiment seed H true (μ::ms) test) true).toReal| ≤ D := by
      rw [hr,hi]
      exact h₁.trans h₃
    calc
      _ ≤ |((experiment seed H false (μ::ms) test) true).toReal - (mid true).toReal| +
          |(mid true).toReal - ((experiment seed H true (μ::ms) test) true).toReal| :=
        abs_sub_le _ _ _
      _ ≤ ms.length * D + D := add_le_add ht hfinal
      _ = _ := by simp [D,add_mul]

/-- Execute the compiled KDF once per independent source, keeping the public matrix fixed. -/
noncomputable def machineBatch (p : KDF.Params) (I : Impl KDF.sig) (b : Bool) (s : p.xSet) :
    List (PMF p.ySet) → PMF (List (List Bool))
  | [] => PMF.pure []
  | μ::ms => (μ.bind fun y => if b then uniformWord p.zLen else KDF.eval p I s y).bind
      fun z => (machineBatch p I b s ms).map (z::·)

theorem evaluator_batch {p : KDF.Params} {H : LeftoverKDF.Hash p} (E : LeftoverKDF.Evaluator p H)
    (b : Bool) (s : p.xSet) (ms : List (PMF p.ySet)) :
    machineBatch p (LeftoverKDF.impl E) b s ms =
    (batch H b s ms).map (List.map List.ofFn) := by
  induction ms with
  | nil => simp [machineBatch,batch]
  | cons μ ms ih =>
    simp only [machineBatch,batch,PMF.map_bind,ih,PMF.map_comp]
    cases b <;> simp [draw,LeftoverKDF.eval_eq,PMF.bind_pure_comp,PMF.bind_map,uniformWord,
      BitString.uniformList,Function.comp_def,PMF.map_comp]

noncomputable def game (p : KDF.Params) (I : Impl KDF.sig) (b : Bool) (ms : List (PMF p.ySet))
    (info : List Bool) (A : Machine) :=
  (Probability.PMF.uniformOfFintype p.xSet).bind fun s =>
    (machineBatch p I b s ms).bind fun zs =>
      (A.run (encodeTuple (KDF.paramsWord p :: info :: s.val :: zs))).map (fun w => decide (w=[true]))

theorem matrix_advantage (sec n m : ℕ) (Y : Finset (List Bool)) (hne : Y.Nonempty)
    (hl : ∀ y ∈ Y, y.length=n) (γ : ℝ) (ms : List (PMF Y))
    (hm : ∀ μ ∈ ms, ∀ x, (μ x).toReal ≤ γ) (info : List Bool) (A : Machine) :
    let p := MatrixKDF.params sec n m Y hne
    let I := LeftoverKDF.impl (MatrixKDF.evaluator sec n m Y hne hl)
    |((game p I false ms info A) true).toReal - ((game p I true ms info A) true).toReal| ≤
      ms.length * (Real.sqrt ((2:ℝ)^m*γ)/2) := by
  intro p I
  let H := MatrixKDF.hash sec n m Y hne
  let f (s : p.xSet) (zs : List (Fin m → Bool)) :=
    (A.run (encodeTuple (KDF.paramsWord p :: info :: s.val :: zs.map List.ofFn))).map
      (fun w => decide (w=[true]))
  have eqv (b : Bool) : game p I b ms info A =
      experiment (Probability.PMF.uniformOfFintype p.xSet) H b ms f := by
    unfold game experiment
    congr 1
    funext s
    rw [show machineBatch p I b s ms = _ from evaluator_batch (MatrixKDF.evaluator sec n m Y hne hl) b s ms,PMF.bind_map]
    rfl
  rw [eqv false,eqv true]
  have hu := MatrixKDF.universal sec n m Y hne hl
  have h := advantage (Probability.PMF.uniformOfFintype p.xSet) H _
    hu (by finiteness) γ ms hm f
  have card : Fintype.card (Fin (MatrixKDF.params sec n m Y hne).zLen → Bool) = 2^m := by
    change Fintype.card (Fin m → Bool) = 2^m
    simp
  apply h.trans
  rw [card]
  norm_cast
  simp [ENNReal.toReal_inv,ENNReal.toReal_natCast,mul_add]
  push_cast
  exact le_rfl

end Foundations.BatchKDF
