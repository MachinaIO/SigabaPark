import Definitions.Def_Foundations_OAEPPairExtractor

/-! # Extracting any represented OAEP candidate with two fixed indices
The recorder is run exactly once per invocation. Selecting the indices
after averaging over the experiment incurs at most a quadratic loss in
the number of public queries. Only the two index literals, and never a
snapshot or a challenge-dependent address, are built into the machine. -/
namespace Foundations.OAEPPairSelection
open SigabaNeo Cslib Cslib.Probability ROM
open scoped ENNReal

structure Snapshot where
  seeds : List Word
  masks : List (Word × Word)

def row (v : Word × Word) := encodeTuple [v.1,v.2]
def pack (s : Snapshot) := encodeTuple [encodeTuple s.seeds,encodeTuple (s.masks.map row)]

def represented (g : Bool) (x : Word) (s : Snapshot) :=
  x∈OAEPTranscriptInverse.pairs s.seeds s.masks (OAEPCandidateTape.join g)

def indexed (g : Bool) (i j : ℕ) (x : Word) (s : Snapshot) :=
  ∃ r v,s.seeds[i]?=some r ∧ s.masks[j]?=some v ∧
    OAEPCandidateTape.join g v.1 (OTP.xorWord r v.2)=x

theorem cover (g : Bool) (x : Word) (s : Snapshot) (Q : ℕ)
    (hs : s.seeds.length≤Q) (hm : s.masks.length≤Q) (h : represented g x s) :
    ∃ k : Fin (Q+1) × Fin (Q+1),indexed g k.1 k.2 x s := by
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp h
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp h
  obtain ⟨i,hi,ei⟩ := List.getElem_of_mem hr
  obtain ⟨j,hj,ej⟩ := List.getElem_of_mem hv
  exact ⟨(⟨i,by omega⟩,⟨j,by omega⟩),r,v,by simp [hi,ei],by simp [hj,ej],eq⟩

noncomputable def solver (g : Bool) (B : Machine) (i j : ℕ) :=
  B.andThenLin (OAEPPairExtractor.machine g B.time i j)

theorem uniform : ∃ K d : ℕ,∀ (g : Bool) (B : Machine) (i j : ℕ),
    (solver g B i j).cost≤K*(1+B.cost+i+j)^d := by
  obtain ⟨C,e,bound⟩ := OAEPPairExtractor.uniform
  refine ⟨500000*C,e+1,?_⟩
  intro g B i j
  let X := 1+B.cost+i+j
  have hx : B.cost≤X := by dsimp [X];omega
  have hs : 1+B.time+i+j≤X := by have := B.time_le_cost;dsimp [X];omega
  apply (Machine.cost_andThenLin_le_mul ..).trans
  calc _ ≤ 500000*X*(C*X^e) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hx)
          ((bound g B.time i j).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)))
       _ = _ := by change _ = _ * X^(e+1);ring

theorem extraction (g : Bool) (B : Machine) (μ : PMF (Word × Word)) (snap : Word → PMF Snapshot)
    (records : ∀ input,B.run input=(snap input).map pack) (Q : ℕ)
    (budget : ∀ z∈μ.support,∀ s∈(snap z.1).support,s.seeds.length≤Q ∧ s.masks.length≤Q) :
    ∃ i≤Q,∃ j≤Q,
      (μ.bind fun z => (snap z.1).map (z.2,·)).toOuterMeasure {p | represented g p.1 p.2} ≤
      ((Q+1:ℕ):ℝ≥0∞)^2 *
        (μ.bind fun z => ((solver g B i j).run z.1).map (z.2,·)).toOuterMeasure {p | p.2=p.1} := by
  classical
  let joint := μ.bind fun z => (snap z.1).map (z.2,·)
  let event := fun k : Fin (Q+1) × Fin (Q+1) =>
    {p : Word × Snapshot | indexed g k.1 k.2 p.1 p.2}
  obtain ⟨k,_,best⟩ := (Finset.univ : Finset (Fin (Q+1) × Fin (Q+1))).exists_max_image
    (fun i => joint.toOuterMeasure (event i)) Finset.univ_nonempty
  refine ⟨k.1,by have := k.1.isLt;omega,k.2,by have := k.2.isLt;omega,?_⟩
  have union : joint.toOuterMeasure {p | represented g p.1 p.2} ≤
      joint.toOuterMeasure (⋃ j,event j) := by
    apply PMF.toOuterMeasure_mono
    intro p hp
    obtain ⟨z,hz,hs⟩ := (PMF.mem_support_bind_iff ..).mp hp.2
    obtain ⟨s,hmem,rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
    obtain ⟨i,hi⟩ := cover g _ s Q (budget z hz s hmem).1 (budget z hz s hmem).2 hp.1
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  have count : joint.toOuterMeasure (⋃ i,event i) ≤
      ((Q+1:ℕ):ℝ≥0∞)^2 * joint.toOuterMeasure (event k) := by
    calc _ ≤ ∑' i,joint.toOuterMeasure (event i) := MeasureTheory.measure_iUnion_le _
         _ ≤ ∑' _ : Fin (Q+1) × Fin (Q+1),joint.toOuterMeasure (event k) :=
           tsum_le_tsum fun i => best i (Finset.mem_univ _)
         _ = _ := by simp [pow_two,mul_assoc]
  apply (union.trans count).trans
  apply mul_le_mul_right
  simp only [joint,PMF.toOuterMeasure_bind_apply]
  apply tsum_le_tsum;intro z;apply mul_le_mul_right
  rw [solver,Machine.run_andThenLin,records,PMF.bind_map,PMF.map_bind,PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_map_apply,←PMF.bind_pure (snap z.1),PMF.toOuterMeasure_bind_apply]
  apply tsum_le_tsum;intro s
  simp only [PMF.bind_pure,Function.comp_apply]
  by_cases supported : s∈(snap z.1).support
  · apply mul_le_mul_right
    by_cases hit : indexed g k.1 k.2 z.2 s
    · obtain ⟨r,v,hr,hv,eq⟩ := hit
      have cap : (pack s).length≤B.time := by
        apply ElGamalM.length_le_time_of_mem B z.1
        rw [records];exact (PMF.mem_support_map_iff ..).mpr ⟨s,supported,rfl⟩
      have run := OAEPPairExtractor.law g B.time k.1 k.2 s.seeds (s.masks.map row) r v.1 v.2 hr
        (by simp [List.getElem?_map,hv,row]) cap
      change (OAEPPairExtractor.machine g B.time k.1 k.2).run (pack s)=_ at run
      simp [Function.comp_def,run,eq];split <;> simp
    · simp [event,hit,Set.preimage]
  · simp [PMF.mem_support_iff] at supported
    simp [supported]

end Foundations.OAEPPairSelection
