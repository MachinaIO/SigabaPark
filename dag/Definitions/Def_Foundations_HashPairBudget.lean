import Definitions.Def_Foundations_HashPrediction
import Definitions.Def_Foundations_NumberKit
import Definitions.Def_Foundations_PRFMAC_Machines
import Definitions.Def_Foundations_PRFMAC_TapeRed
import Mathlib.MeasureTheory.Measure.Real

/-!
# Pair tests for multi-query universal hashing

Boneh–Shoup v0.6, Lemma 7.1, p. 254. In the Foundations nonuniform machine
model each fixed pair can be tested by a two-tape program emitting that pair.
A union over unordered positions incurs exactly binomial(Q,2) tests. The program
description and clock depend polynomially on the encoded public input and pair lengths.
-/
namespace Foundations.HashPairBudget
open SigabaNeo SigabaNeo.Tape NumberKit MeasureTheory
abbrev Word := List Bool

local instance : MeasurableSpace Word := ⊤
local instance : DiscreteMeasurableSpace Word := ⟨fun _ => trivial⟩

def width (p : UHF.Params) := 4 * p.msgLens.sup id + 2

def budget (p : UHF.Params) : ℕ :=
  let W := width p
  let S := 60 * W + 40
  progClock (UHF.paramsWord p).length (W+1) + 54 * S * Machine.entryBits 2 S 0

noncomputable def printer (p : UHF.Params) (a b : Word) : Machine :=
  let w := encodeTuple [a,b]
  progMachine (emitW (1 : Fin 2) w) (UHF.paramsWord p).length (w.length+1)

theorem printer_run (p : UHF.Params) (a b : Word) :
    (printer p a b).run (UHF.paramsWord p) = PMF.pure (encodeTuple [a,b]) := by
  rw [printer, run_progMachine _ (wf_emitW ..) (coinFree_emitW ..) (pb_emitW _ _) _ le_rfl,
    run_emitW]
  simp [inputStore]

theorem printer_cost (p : UHF.Params) (a b : Word)
    (ha : UHF.IsMsg p.msgLens a) (hb : UHF.IsMsg p.msgLens b) :
    (printer p a b).cost ≤ budget p := by
  have h₁ : a.length ≤ p.msgLens.sup id := Finset.le_sup (f := id) ha
  have h₂ : b.length ≤ p.msgLens.sup id := Finset.le_sup (f := id) hb
  have hw : (encodeTuple [a,b]).length ≤ width p := by
    rw [Glue.length_encodeTuple]; simp [width]; omega
  unfold printer budget
  rw [cost_progMachine, size_emitW]
  simp only [Nat.reducePow, Nat.mul_one]
  have hs : 60 * (encodeTuple [a,b]).length + 36 + 4 ≤ 60 * width p + 40 := by omega
  have hd := Nat.size_le_size hs
  unfold progClock primTime Machine.entryBits
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.size_zero, Nat.add_zero] at *
  nlinarith only [hw, hs, hd, Nat.mul_self_le_mul_self hw,
    Nat.mul_le_mul hs hd, Nat.mul_le_mul_right (UHF.paramsWord p).length hw]

noncomputable def value (p : UHF.Params) (I : Impl UHF.sig) (k m : Word) : Word :=
  (CarterWegmanPoly.hash_pure I (UHF.paramsWord p) k m).choose

theorem hash_eq (p : UHF.Params) (I : Impl UHF.sig) (k m : Word) :
    UHF.hash I (UHF.paramsWord p) k m = PMF.pure (value p I k m) :=
  (CarterWegmanPoly.hash_pure I (UHF.paramsWord p) k m).choose_spec

theorem prob_decide (μ : PMF Word) (E : Word → Prop) [DecidablePred E] :
    prob (μ.map fun k => decide (E k)) (· = true) = μ.toMeasure.real {k | E k} := by
  unfold prob Measure.real
  rw [PMF.toOuterMeasure_map_apply, PMF.toMeasure_apply_eq_toOuterMeasure_apply]
  · simp [Set.preimage]
  · trivial

theorem pair_le (p : UHF.Params) (I : Impl UHF.sig) (h : UHF.ComputationalUHF p I)
    (a b : Word) (ha : UHF.IsMsg p.msgLens a) (hb : UHF.IsMsg p.msgLens b) (hab : a ≠ b) :
    (uniformWord p.keyLen).toMeasure.real {k | value p I k a = value p I k b} ≤
      budget p / (2 : ℝ)^p.secBits := by
  have hwin := h (printer p a b)
  have hd : decodeArgs 2 (encodeTuple [a,b]) = some [a,b] :=
    PRFMAC.TapeRed.decodeArgs_encodeTuple [a,b]
  have hv : UHF.IsMsg p.msgLens a ∧ UHF.IsMsg p.msgLens b ∧ a ≠ b := ⟨ha,hb,hab⟩
  unfold UHF.uhfExp WinBits at hwin
  simp only [printer_run, PMF.pure_bind, UHF.uhfWins, hd, if_pos hv, hash_eq, PMF.pure_map, PMF.bind_pure_comp] at hwin
  change (2 : ℝ)^p.secBits * prob ((uniformWord p.keyLen).map (fun k => decide (value p I k a = value p I k b))) (· = true) ≤ _ at hwin
  rw [prob_decide] at hwin
  have hc : ((printer p a b).cost : ℝ) ≤ budget p := by exact_mod_cast printer_cost p a b ha hb
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_comm]
  exact hwin.trans hc

theorem list_le (p : UHF.Params) (I : Impl UHF.sig) (h : UHF.ComputationalUHF p I)
    (ms : List Word) (hm : ∀ a ∈ ms, UHF.IsMsg p.msgLens a) (hd : ms.Nodup) :
    (uniformWord p.keyLen).toMeasure.real {k | ¬(ms.map (value p I k)).Nodup} ≤
      (ms.length.choose 2 : ℝ) * (budget p / (2 : ℝ)^p.secBits) := by
  classical
  let pairs := (Finset.univ : Finset (Fin ms.length × Fin ms.length)).filter (fun x => x.1 < x.2)
  let E := fun x : Fin ms.length × Fin ms.length =>
    {k | value p I k (ms.get x.1) = value p I k (ms.get x.2)}
  have sub : {k | ¬(ms.map (value p I k)).Nodup} ⊆ ⋃ x ∈ pairs, E x := by
    intro k hk
    have hn : ¬ Function.Injective (fun i : Fin ms.length => value p I k (ms.get i)) := by
      intro hi
      apply hk
      apply List.nodup_iff_injective_get.mpr
      intro i j hij
      have eq := hi (a₁ := i.cast (by simp)) (a₂ := j.cast (by simp)) (by simpa using hij)
      exact Fin.ext (congrArg (fun x : Fin ms.length => x.val) eq)
    unfold Function.Injective at hn
    push_neg at hn
    obtain ⟨i,j,he,hij⟩ := hn
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.mem_iUnion₂.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, he⟩
    · exact Set.mem_iUnion₂.mpr ⟨(j,i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, he.symm⟩
  calc
    _ ≤ _ := measureReal_mono (μ := (uniformWord p.keyLen).toMeasure) sub (measure_ne_top _ _)
    _ ≤ _ := measureReal_biUnion_finset_le pairs E
    _ ≤ ∑ _x ∈ pairs, (budget p / (2 : ℝ)^p.secBits) := by
      refine Finset.sum_le_sum fun x hx => pair_le p I h _ _
        (hm _ (List.get_mem ..)) (hm _ (List.get_mem ..)) ?_
      exact fun e => (Finset.mem_filter.mp hx).2.ne (hd.get_inj_iff.mp e)
    _ = _ := by simp [pairs, Fintype.card_product_filter_lt]

theorem adv_le (p : UHF.Params) (I : Impl UHF.sig)
    (h : UHF.ComputationalUHF p I) (A : Machine) (Q : ℕ)
    (hq : ∀ w ∈ (A.run (UHF.paramsWord p)).support, ∀ ms, UHF.decodeList w = some ms →
      ms.Nodup → (∀ m ∈ ms, UHF.IsMsg p.msgLens m) → ms.length ≤ Q) :
    prob (UHF.muhfExp p I A) (· = true) ≤
      (Q.choose 2 : ℝ) * (budget p / (2 : ℝ)^p.secBits) := by
  classical
  let μ := A.run (UHF.paramsWord p)
  let S := fun w => (uniformWord p.keyLen).bind fun k => UHF.muhfWins p I k w
  have law : UHF.muhfExp p I A = μ.bind (fun w => if w ∈ μ.support then S w else PMF.pure false) := by
    unfold UHF.muhfExp
    rw [PMF.bind_comm]
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun w hw => by simp [hw, S, μ] at *
  rw [law]
  apply HashPrediction.mix_le _ _ _ (by positivity)
  intro w
  by_cases hw : w ∈ μ.support
  · rw [if_pos hw]
    cases hd : UHF.decodeList w with
    | none => simp [S, UHF.muhfWins, hd, CarterWegman.prob_true]; positivity
    | some ms =>
      by_cases hv : (∀ m ∈ ms, UHF.IsMsg p.msgLens m) ∧ ms.Nodup
      · have hlaw : S w = (uniformWord p.keyLen).map
            (fun k => decide (¬(ms.map (value p I k)).Nodup)) := by
          unfold S
          rw [← PMF.bind_pure_comp]
          apply congrArg (PMF.bind _)
          funext k
          simp only [UHF.muhfWins, hd, if_pos hv, hash_eq]
          have hm : ms.mapM (fun m => PMF.pure (value p I k m)) =
              PMF.pure (ms.map (value p I k)) := by
            clear hd hv
            induction ms with
            | nil => rfl
            | cons m ms ih => simp [List.mapM_cons, ih, Cslib.Probability.PMF.monad_bind_eq_bind]
          rw [hm, PMF.pure_map]
          simp only [Function.comp_apply, eq_iff_iff]
        rw [hlaw, prob_decide]
        refine (list_le p I h ms hv.1 hv.2).trans ?_
        gcongr
        exact hq w hw ms hd hv.2 hv.1
      · simp [S, UHF.muhfWins, hd, hv, CarterWegman.prob_true]; positivity
  · simp [hw, CarterWegman.prob_true]; positivity

end Foundations.HashPairBudget
