import Definitions.Def_Foundations_MerklePuzzleRecovery
import Definitions.Def_Foundations_MerklePuzzleKeyExposure

/-! # An unconditional recovery bound in the shared ideal cipher

For every adaptive observer of Protocol 10.1, including forward and inverse
queries, bound the entire event that its guess equals Alice's selected
secret. The terms account for querying the selected key, for a secret equal
to a public label or marker, and for guessing any other value. The upper bound
scales with the key space; it does not assume independent ciphers per puzzle.
-/
namespace Foundations.MerklePuzzleFullRecovery
open MerklePuzzleTranscript MerklePuzzleAdaptive MerklePuzzleSecretView MerklePuzzleLocalSymmetry
open MerklePuzzleRecovery PermutationDomains Cslib.Probability

variable {K M I : Type} [Fintype K] [Fintype M] [Fintype I]
  [DecidableEq K] [DecidableEq M] [DecidableEq I] [Nonempty K] [Nonempty M]

theorem marginal (i : I) :
    (PMF.uniformOfFintype (Sample K M I)).map (fun s => s.2 i)=PMF.uniformOfFintype M := by
  rw [←PMF.uniformOfFintype_prod,_root_.PMF.map_bind]
  have eq (w : World K M I) : ((PMF.uniformOfFintype (I → M)).map (fun s => (w,s))).map
      (fun s => s.2 i)=PMF.uniformOfFintype M := by
    rw [_root_.PMF.map_comp,←PMF.pi_uniformOfFintype]
    exact PMF.pi_map_eval _ i
  simp only [eq,_root_.PMF.bind_const]

theorem recovery (zero : M) (label : I → M) (perm : Equiv.Perm I) (j : I)
    (ask : Public I M → Ask K M) (Q : ℕ) (guess : View K I M → M)
    (hq : Q≤Fintype.card K) (hm : (known zero label)ᶜ.Nonempty) :
    let D := PMF.uniformOfFintype (Sample K M I)
    let look := obs zero label perm j ask Q
    D.toOuterMeasure {s | s.2 (perm j)=guess (look s)} ≤
      (Q : ENNReal)/(Fintype.card K+1-Q : ℕ) + (known zero label).card/(Fintype.card M : ENNReal) +
      1/((known zero label)ᶜ.card : ENNReal) := by
  classical
  intro D look
  let T := known zero label
  let bad : Set (Sample K M I) := {s | ¬Miss (look s) (s.1.2 (perm j))}
  let exposed : Set (Sample K M I) := {s | s.2 (perm j) ∈ T}
  let good : Set (Sample K M I) := {s | ∃ v, hitFree zero label perm j ask Q s=some v ∧
    guess v ∉ T ∧ s.2 (perm j)=guess v}
  have covers : {s : Sample K M I | s.2 (perm j)=guess (look s)} ⊆ (bad ∪ exposed) ∪ good := by
    intro s hs
    by_cases m : Miss (look s) (s.1.2 (perm j))
    · by_cases h : s.2 (perm j) ∈ T
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨look s,if_pos m,hs ▸ h,hs⟩
    · exact Or.inl (Or.inl m)
  have key : D.toOuterMeasure bad ≤ (Q : ENNReal)/(Fintype.card K+1-Q : ℕ) := by
    apply (ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast (show Fintype.card K+1-Q≠0 by omega)))
      (.inl (by simp))).2
    rw [mul_comm]; exact MerklePuzzleKeyExposure.cumulative zero label perm j ask Q
  have secret : D.toOuterMeasure exposed = T.card/(Fintype.card M : ENNReal) := by
    change D.toOuterMeasure ((fun s : Sample K M I => s.2 (perm j)) ⁻¹' (T : Set M))=_
    rw [←_root_.PMF.toOuterMeasure_map_apply,marginal,_root_.PMF.toOuterMeasure_apply_finset]
    simp [PMF.uniformOfFintype_apply,div_eq_mul_inv]
  have other : D.toOuterMeasure good ≤ 1/(Tᶜ.card : ENNReal) := by
    apply (ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hm.card_pos.ne')) (.inl (by simp))).2
    rw [mul_comm]; exact good_bound zero label perm j ask Q guess
  exact (D.toOuterMeasure.mono covers).trans ((MeasureTheory.measure_union_le (μ:=D.toOuterMeasure) _ _).trans
    (add_le_add ((MeasureTheory.measure_union_le (μ:=D.toOuterMeasure) _ _).trans (add_le_add key secret.le)) other))

/-- Includes independently drawn observer coins, a uniform shuffle, and Bob's uniform slot. -/
noncomputable def experiment {R : Type} (coins : PMF R) (zero : M) (label : I → M)
    [Nonempty I] (ask : R → Public I M → Ask K M) (Q : ℕ) (guess : R → View K I M → M) : PMF Bool :=
  coins.bind fun r => (PMF.uniformOfFintype (Equiv.Perm I × I)).bind fun h =>
    (PMF.uniformOfFintype (Sample K M I)).map fun s =>
      decide (s.2 (h.1 h.2)=guess r (obs zero label h.1 h.2 (ask r) Q s))

private theorem bound_bind {A X : Type} (p : PMF A) (g : A → PMF X) (E : Set X) (B : ENNReal)
    (h : ∀ a, (g a).toOuterMeasure E ≤ B) : (p.bind g).toOuterMeasure E ≤ B := by
  rw [_root_.PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' a, p a * B := tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)
    _ = _ := by rw [ENNReal.tsum_mul_right,_root_.PMF.tsum_coe,one_mul]

theorem full {R : Type} [Nonempty I] (coins : PMF R) (zero : M) (label : I → M)
    (ask : R → Public I M → Ask K M) (Q : ℕ) (guess : R → View K I M → M)
    (hq : Q≤Fintype.card K) (hm : (known zero label)ᶜ.Nonempty) :
    (experiment coins zero label ask Q guess).toOuterMeasure {true} ≤
      (Q : ENNReal)/(Fintype.card K+1-Q : ℕ) + (known zero label).card/(Fintype.card M : ENNReal) +
      1/((known zero label)ᶜ.card : ENNReal) := by
  unfold experiment
  apply bound_bind
  intro r
  apply bound_bind
  intro h
  rw [_root_.PMF.toOuterMeasure_map_apply]
  convert recovery zero label h.1 h.2 (ask r) Q (guess r) hq hm using 1
  congr 1
  ext s
  simp

/-- The finite-key bound, clamped by one in the degenerate parameter regimes. -/
noncomputable def risk (keys blocks publicBlocks Q : ℕ) : ENNReal :=
  if Q≤keys ∧ publicBlocks<blocks then min 1
    ((Q : ENNReal)/(keys+1-Q : ℕ) + publicBlocks/(blocks : ENNReal) + 1/((blocks-publicBlocks : ℕ) : ENNReal))
  else 1

theorem all_parameters {R : Type} [Nonempty I] (coins : PMF R) (zero : M) (label : I → M)
    (ask : R → Public I M → Ask K M) (Q : ℕ) (guess : R → View K I M → M) :
    (experiment coins zero label ask Q guess).toOuterMeasure {true} ≤
      risk (Fintype.card K) (Fintype.card M) (known zero label).card Q := by
  classical
  let D := experiment coins zero label ask Q guess
  have total : D.toOuterMeasure {true}≤1 :=
    (D.toOuterMeasure.mono (Set.subset_univ _)).trans_eq ((D.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _))
  unfold risk
  split
  next h =>
    apply le_min total
    have nonempty : (known zero label)ᶜ.Nonempty := by
      rw [←Finset.card_pos,Finset.card_compl];omega
    simpa [Finset.card_compl] using full coins zero label ask Q guess h.1 nonempty
  next => exact total

end Foundations.MerklePuzzleFullRecovery
