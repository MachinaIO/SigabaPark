import Definitions.Def_Foundations_FDHAdaptiveVerification

/-! # A single FDH programming slot across generated keys
Key generation precedes the native two-port attack. The averaging keeps
the slot independent of the key, adversary coins, cache and eventual
message. The real permutation game is coupled to the preimage simulation
and includes the final verification query. -/
namespace Foundations.FDHGeneratedSlotLoss
open Classical SigabaNeo Cslib ROM FDHROM FDHAdaptiveGuess FDHAdaptiveSlotTrace
open FDHAdaptiveVerification FDHAdaptiveOrigin FDHAdaptiveGuessLoss
open scoped ENNReal

noncomputable def wins (r : Result × State) := ∃ m,accepted m r.1=true ∧ m∉r.2.schemeLog

theorem measureScore {α : Type} (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    (μ.map (fun z => decide (P z))).toOuterMeasure {true}=μ.toOuterMeasure {z | P z} := by
  rw [PMF.toOuterMeasure_map_apply]
  congr 1
  ext z;simp

theorem realLaw (h : ROM.Params) (allowed : Word → Bool) (f inv : Word → Word)
    (permutation : (uniformWord h.outLen).map f=uniformWord h.outLen) (inverse : Function.LeftInverse inv f)
    (A : Machine 2) (input : Word) :
    (ProbOracleComp.runWith (real h allowed inv) (verified h allowed f A input) empty).map (fun r => decide (wins r)) =
    (trace h allowed f (verified h allowed f A input) empty).map (fun r => decide (wins r.2)) := by
  have rep := ProbOracleComp.runWith_map_state _ _ (visible f) (oneStep h allowed f inv permutation inverse)
    (verified h allowed f A input) empty
  have eq : visible f empty=empty := rfl
  rw [eq] at rep
  rw [←rep,PMF.map_comp,←forget h allowed f (verified h allowed f A input) empty,PMF.map_comp]
  rfl

theorem loss {K : Type} (h : ROM.Params) (allowed : Word → Bool) (kg : PMF K) (f inv : K → Word → Word)
    (permutation : ∀ k∈kg.support,(uniformWord h.outLen).map (f k)=uniformWord h.outLen)
    (inverse : ∀ k∈kg.support,Function.LeftInverse (inv k) (f k))
    (A : Machine 2) (input : K → Word) :
    ∃ j : Fin (A.time+1),prob (kg.bind (fun k => ProbOracleComp.runWith (real h allowed (inv k))
      (verified h allowed (f k) A (input k)) empty)) wins ≤
      (A.time+1 : ℕ)*prob (kg.bind (fun k => (uniformWord h.outLen).bind fun x =>
        atSlot h allowed (f k) accepted (some (f k x)) (verified h allowed (f k) A (input k)) j empty)) (·=true) := by
  let C := fun k => verified h allowed (f k) A (input k)
  let rows := fun k => trace h allowed (f k) (C k) empty
  let μ := kg.bind rows
  let E := fun j : Fin (A.time+1) => {r : Row Result | score accepted j r=true}
  let value := fun j => μ.toOuterMeasure (E j)
  obtain ⟨j,_,best⟩ := Finset.univ.exists_max_image value Finset.univ_nonempty
  refine ⟨j,?_⟩
  have original : (kg.bind (fun k => ProbOracleComp.runWith (real h allowed (inv k)) (C k) empty)).map
      (fun r => decide (wins r)) = μ.map (fun r => decide (wins r.2)) := by
    unfold μ
    rw [PMF.map_bind,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro k hk
    exact realLaw h allowed (f k) (inv k) (permutation k hk) (inverse k hk) A (input k)
  have images : μ.map (score accepted j)=kg.bind (fun k => (uniformWord h.outLen).bind fun x =>
      atSlot h allowed (f k) accepted (some (f k x)) (C k) j empty) := by
    unfold μ rows;rw [PMF.map_bind];simp_rw [planting]
  have covers : μ.toOuterMeasure {r | wins r.2} ≤ μ.toOuterMeasure (⋃ i,E i) := by
    apply μ.toOuterMeasure_mono
    rintro r ⟨⟨m,yes,clean⟩,hr⟩
    obtain ⟨k,_,hk⟩ := (PMF.mem_support_bind_iff ..).mp hr
    have endmem : r.2∈(ProbOracleComp.runWith (simulated h allowed (f k)) (C k) empty).support := by
      rw [←forget]
      exact (PMF.mem_support_map_iff ..).mpr ⟨r,hk,rfl⟩
    change r.2∈(ProbOracleComp.runWith _ (_ >>= _) _).support at endmem
    rw [ProbOracleComp.runWith_bind] at endmem
    obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp endmem
    have present := cached h allowed (f k) z.1 m z.2 r.2 hz yes
    have found := (located h allowed (f k) m (C k) empty r hk).2 (by simp [empty]) present
    obtain ⟨n,hn,eq⟩ := List.getElem_of_mem (found.resolve_right clean)
    have size := lengthBound h allowed (f k) (C k) empty r (A.time+1) (budget ..) hk
    exact Set.mem_iUnion.mpr ⟨⟨n,by omega⟩,by simp [E,score,hn,eq,FDHAdaptivePivot.unsignedScore,yes,clean]⟩
  have le : μ.toOuterMeasure {r | wins r.2} ≤ (↑(A.time+1 : ℕ) : ℝ≥0∞)*value j := calc
    _ ≤ _ := covers
    _ ≤ ∑' i,μ.toOuterMeasure (E i) := MeasureTheory.measure_iUnion_le _
    _ ≤ ∑' _ : Fin (A.time+1),value j := tsum_le_tsum fun i => best i (Finset.mem_univ _)
    _ = _ := by simp
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Probability.PMF.toOuterMeasure_ne_top μ _)) le
  have event := congrArg (fun d : PMF Bool => d.toOuterMeasure {true}) original
  simp only [measureScore] at event
  change prob _ wins ≤ (↑(A.time+1 : ℕ) : ℝ)*prob _ (·=true)
  rw [←images,prob,prob,PMF.toOuterMeasure_map_apply]
  change _ ≤ (↑(A.time+1 : ℕ) : ℝ)*(value j).toReal
  rw [event]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast] using real
end Foundations.FDHGeneratedSlotLoss
