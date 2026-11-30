import Definitions.Def_Foundations_ThresholdFormulaMatrix
import Definitions.Def_Foundations_ThresholdSpanTape

/-! Connecting the recursive compiler for Theorem 22.16 to the prime-field
dealer. Enumeration determines only word order. No basis of the formula's
semantic submodule enters the matrix. -/
namespace Foundations.ThresholdFormulaDealer
open Cslib SigabaNeo.Lattices.Algo ThresholdFormulaSharing ThresholdFormulaMatrix
open PrimeShamirWords PrimeShamirTapeSchemes
open scoped ENNReal
variable {I : Type} {q d m k : ℕ} [Fact q.Prime] {f : Formula I d}

def coeff (rows : Fin m ≃ Leaf f) (cols : Fin k ≃ Col f) (i : Fin m) : Form q k :=
  (1,fun j => entry f (rows i) (cols j))

theorem coeff_eval (rows : Fin m ≃ Leaf f) (cols : Fin k ≃ Col f) (i : Fin m) (a : ZMod q) (r : Fin k → ZMod q) :
    PrimeShamirWords.eval (coeff rows cols i) a r=ThresholdFormulaMatrix.eval f a (r ∘ cols.symm) (rows i) := by
  have h := cols.sum_comp (fun z => entry f (rows i) z * r (cols.symm z))
  simpa [coeff,PrimeShamirWords.eval,ThresholdFormulaMatrix.eval,Function.comp_def] using congrArg (a+·) h

def linear (rows : Fin m ≃ Leaf f) (cols : Fin k ≃ Col f) (i : Fin m) : ThresholdSpanTape.Linear q k where
  toFun x := PrimeShamirWords.eval (coeff rows cols i) x.1 x.2
  map_add' x y := by simp [PrimeShamirWords.eval,mul_add,Finset.sum_add_distrib,Pi.add_apply]; abel
  map_smul' x y := by simp [PrimeShamirWords.eval,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum,mul_left_comm]

noncomputable def visible (rows : Fin m ≃ Leaf f) (J : Set I) : Finset (Fin m) :=
  open scoped Classical in Finset.univ.filter (fun i => label f (rows i) ∈ J)

theorem recognizes (hf : fits q f) (rows : Fin m ≃ Leaf f) (cols : Fin k ≃ Col f) (J : Set I) :
    ThresholdSpanSharing.accepts (linear (q := q) rows cols) (visible rows J) ↔ accepts J f := by
  classical
  constructor
  · intro h
    by_contra hJ
    obtain ⟨w,hw,hz⟩ := (blind_iff J f hf 1).2 (Or.inr hJ)
    obtain ⟨r,hr⟩ := (represents f 1 w).mp hw
    obtain ⟨c,hc⟩ := ThresholdSpanSharing.reconstruct _ _ h
    have hh := hc 1 (r ∘ cols)
    have eq (j : visible rows J) : linear rows cols j.val ((1:ZMod q),r ∘ cols)=0 := by
      change PrimeShamirWords.eval _ _ _=_
      rw [coeff_eval]
      simpa [Function.comp_def,← hr] using hz (rows j.val) ((Finset.mem_filter.mp j.property).2)
    simp only [eq,mul_zero,Finset.sum_const_zero] at hh
    exact zero_ne_one hh
  · intro hJ
    apply mem_span_of_iInf_ker_le_ker
    rintro ⟨a,r⟩ hv
    let w := ThresholdFormulaMatrix.eval f a (r ∘ cols.symm)
    have hw := (represents f a w).2 ⟨_,fun _ => rfl⟩
    have hz : blind f J a := by
      refine ⟨w,hw,fun j hj => ?_⟩
      let i := rows.symm j
      have hi : i∈visible rows J := by simp [i,visible,hj]
      have hh : linear rows cols i (a,r)=0 := (Submodule.mem_iInf _).mp hv ⟨i,hi⟩
      change PrimeShamirWords.eval _ _ _=0 at hh
      rw [coeff_eval] at hh
      simpa [i,w] using hh
    exact ((blind_iff J f hf a).1 hz).resolve_right (not_not_intro hJ)

theorem output {w : ℕ} (hw : 2*q≤2^w) (b : ℕ) (rows : Fin m ≃ Leaf f) (cols : Fin k ≃ Col f) (a : ZMod q) :
    (sharing w b (coeff (q := q) rows cols)).run (toBits w a.val) =
      (LinearSigma.draws q b k).map (fun r => pack w (fun i => ThresholdFormulaMatrix.eval f a (r ∘ cols.symm) (rows i))) := by
  simpa only [coeff_eval] using sharing_law hw b (coeff rows cols) a

theorem privacy {w : ℕ} (hw : 2*q≤2^w) (b : ℕ) (hf : fits q f)
    (rows : Fin m ≃ Leaf f) (cols : Fin k ≃ Col f) (J : Set I) (hj : ¬accepts J f) (a z : ZMod q) :
    SigmaProtocol.StatClose (PrimeShamirTapePrivacy.view w b (coeff rows cols) (visible rows J) a)
      (PrimeShamirTapePrivacy.view w b (coeff rows cols) (visible rows J) z) ((k:ℝ≥0∞)*((q:ℝ≥0∞)/2^b)) := by
  apply PrimeShamirTapePrivacy.private_of_ideal hw
  exact ThresholdSpanSharing.privacy (linear rows cols) (visible rows J) (fun h => hj ((recognizes hf rows cols J).1 h)) a z

theorem recover {w n : ℕ} (hw : 2*q≤2^w) (hf : fits q f) (rows : Fin m ≃ Leaf f)
    (cols : Fin k ≃ Col f) (J : Set I) (hj : accepts J f) (e : Fin n ≃ visible rows J) :
    ∃ c : Fin n → ZMod q, (recovery w c).cost ≤
        1000000000000000000*(w*n+PrimeShamirTape.work w (w*n) 1 0+10)^3 ∧
      ∀ (a : ZMod q) (r : Fin k → ZMod q), (recovery w c).run (pack w (fun i => ThresholdFormulaMatrix.eval f a
        (r ∘ cols.symm) (rows (e i).val)))=PMF.pure (toBits w a.val) := by
  obtain ⟨c,hc⟩ := ThresholdSpanTape.recover_qualified hw (linear rows cols) (visible rows J)
    ((recognizes hf rows cols J).2 hj) e
  exact ⟨c,recovery_cost w c,fun a r => by simpa only [linear,LinearMap.coe_mk,AddHom.coe_mk,coeff_eval] using hc a r⟩

end Foundations.ThresholdFormulaDealer
