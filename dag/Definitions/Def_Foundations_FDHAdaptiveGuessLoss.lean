import Definitions.Def_Foundations_FDHAdaptiveOrigin

/-! # Query loss of the image-only adaptive FDH simulator
For a bounded client, any accepted unsigned message present in its final
preimage cache must have appeared at one of the available pivot slots.
A single fixed slot achieves the resulting multiplicative query bound. -/
namespace Foundations.FDHAdaptiveGuessLoss
open SigabaNeo Cslib ROM FDHROM FDHAdaptiveGuess FDHAdaptiveSlotTrace FDHAdaptiveOrigin
open scoped ENNReal

def charge : (ℕ ⊕ (Fin 2 × Word)) → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem lengthBound {α : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (C : Client α) (s : State) (r : Row α) (Q : ℕ)
    (cap : C.IsCostBounded charge Q) (hr : r∈(trace h allowed f C s).support) : r.1.length≤Q := by
  induction C generalizing s r Q with
  | pure z =>
    simp [trace] at hr
    subst r;simp
  | liftBind q k ih =>
    obtain ⟨pos,tail⟩ := OracleComp.IsCostBounded.liftBind_iff.mp cap
    cases q with
    | inl b =>
      obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hr
      exact ih z s r Q (by simpa [charge] using tail z) hz
    | inr q =>
      obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hr
      obtain ⟨row,hrow,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      have len := ih z.1 z.2 row _ (tail z.1) hrow
      simp [charge] at pos len
      simp;omega

theorem bound {α : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (C : Client α) (Q : ℕ) (cap : C.IsCostBounded charge (Q+1)) (accept : Word → α → Bool) :
    ∃ j : Fin (Q+1), prob (ProbOracleComp.runWith (simulated h allowed f) C empty)
        (fun r => ∃ m, accept m r.1=true ∧ r.2.table.lookup m≠none ∧ m∉r.2.schemeLog) ≤
      (Q+1 : ℕ)*prob ((uniformWord h.outLen).bind fun x => atSlot h allowed f accept (some (f x)) C j empty) (·=true) := by
  classical
  let μ := trace h allowed f C empty
  let E := fun j : Fin (Q+1) => {r : Row α | score accept j r=true}
  let val := fun j => μ.toOuterMeasure (E j)
  obtain ⟨j,_,best⟩ := Finset.univ.exists_max_image val Finset.univ_nonempty
  refine ⟨j,?_⟩
  rw [←forget h allowed f C empty,←planting,prob,PMF.toOuterMeasure_map_apply,prob,PMF.toOuterMeasure_map_apply]
  let event := {r : Row α | ∃ m,accept m r.2.1=true ∧ r.2.2.table.lookup m≠none ∧ m∉r.2.2.schemeLog}
  have covers : μ.toOuterMeasure event ≤ μ.toOuterMeasure (⋃ i,E i) := by
    apply μ.toOuterMeasure_mono
    rintro r ⟨⟨m,yes,root,unsigned⟩,hr⟩
    have found := (located h allowed f m C empty r hr).2 (by simp [empty]) root
    obtain ⟨n,hn,eq⟩ := List.getElem_of_mem (found.resolve_right unsigned)
    have size := lengthBound h allowed f C empty r (Q+1) cap hr
    exact Set.mem_iUnion.mpr ⟨⟨n,by omega⟩,by simp [E,score,hn,eq,FDHAdaptivePivot.unsignedScore,yes,unsigned]⟩
  have loss : μ.toOuterMeasure event ≤ (↑(Q+1 : ℕ) : ℝ≥0∞)*val j := calc
    _ ≤ _ := covers
    _ ≤ ∑' i, μ.toOuterMeasure (E i) := MeasureTheory.measure_iUnion_le _
    _ ≤ ∑' _ : Fin (Q+1),val j := tsum_le_tsum fun i => best i (Finset.mem_univ _)
    _ = _ := by simp
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Probability.PMF.toOuterMeasure_ne_top μ _)) loss
  change (μ.toOuterMeasure event).toReal ≤ (↑(Q+1 : ℕ) : ℝ)*(val j).toReal
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast] using real
end Foundations.FDHAdaptiveGuessLoss
