import Definitions.Def_Foundations_OAEPCachePair
import Definitions.Def_Foundations_OAEPTableGrowth

/-! # Native extraction from same-execution ROM cache hits
Two fixed slot indices suffice after averaging over the input distribution.
The size bound uses the clock of the explicit native cache machine. -/
namespace Foundations.OAEPCacheSolver
open SigabaNeo Cslib Cslib.Probability GGM ROM ROMKDF.CacheEncoding OAEPSnapshotSlot
open scoped ENNReal

def indexed (g : Bool) (a b i j : ℕ) (x : Word) (ws : List Word) :=
  ∃ r s u v,ws[i]?=some (encE (r,false,u)) ∧ ws[j]?=some (encE (s,false,v)) ∧
    OAEPCandidateTape.join g (s.drop b) (OTP.xorWord (r.drop a) v)=x

def represented (g : Bool) (a b : ℕ) (x : Word) (ws : List Word) :=
  ∃ r s u v,encE (r,false,u)∈ws ∧ encE (s,false,v)∈ws ∧
    OAEPCandidateTape.join g (s.drop b) (OTP.xorWord (r.drop a) v)=x

theorem cover (g : Bool) (a b : ℕ) (x : Word) (ws : List Word) (Q : ℕ) (len : ws.length≤Q)
    (h : represented g a b x ws) : ∃ k : Fin (Q+1) × Fin (Q+1),indexed g a b k.1 k.2 x ws := by
  obtain ⟨r,s,u,v,hi,hj,eq⟩ := h
  obtain ⟨i,il,iw⟩ := List.getElem_of_mem hi
  obtain ⟨j,jl,jw⟩ := List.getElem_of_mem hj
  exact ⟨(⟨i,by omega⟩,⟨j,by omega⟩),r,s,u,v,by simp [il,iw],by simp [jl,jw],eq⟩

noncomputable def solver (g : Bool) (B : Machine) (i j a b : ℕ) :=
  B.andThenLin (OAEPCachePair.machine g B.time i j a b)

private theorem extract (g : Bool) (a b : ℕ) (B : Machine) (μ : PMF (Word × Word))
    (snap : Word → PMF (List Word)) (records : ∀ x,B.run x=(snap x).map encodeTuple)
    (Q : ℕ) (budget : ∀ z∈μ.support,∀ s∈(snap z.1).support,s.length≤Q) :
    ∃ i≤Q,∃ j≤Q,
      (μ.bind fun z => (snap z.1).map (z.2,·)).toOuterMeasure {p | represented g a b p.1 p.2} ≤
      ((Q+1:ℕ):ℝ≥0∞)^2 *
        (μ.bind fun z => ((solver g B i j a b).run z.1).map (z.2,·)).toOuterMeasure {p | p.2=p.1} := by
  classical
  let joint := μ.bind fun z => (snap z.1).map (z.2,·)
  let event := fun k : Fin (Q+1) × Fin (Q+1) =>
    {p : Word × List Word | indexed g a b k.1 k.2 p.1 p.2}
  obtain ⟨k,_,best⟩ := (Finset.univ : Finset (Fin (Q+1) × Fin (Q+1))).exists_max_image
    (fun i => joint.toOuterMeasure (event i)) Finset.univ_nonempty
  refine ⟨k.1,by have := k.1.isLt;omega,k.2,by have := k.2.isLt;omega,?_⟩
  have union : joint.toOuterMeasure {p | represented g a b p.1 p.2} ≤
      joint.toOuterMeasure (⋃ j,event j) := by
    apply PMF.toOuterMeasure_mono
    intro p hp
    obtain ⟨z,hz,hs⟩ := (PMF.mem_support_bind_iff ..).mp hp.2
    obtain ⟨s,hmem,rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
    obtain ⟨i,hi⟩ := cover g a b _ s Q (budget z hz s hmem) hp.1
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
    by_cases hit : indexed g a b k.1 k.2 z.2 s
    · obtain ⟨r,saddr,u,v,hr,hv,eq⟩ := hit
      have cap : (encodeTuple s).length≤B.time := by
        apply ElGamalM.length_le_time_of_mem B z.1
        rw [records];exact (PMF.mem_support_map_iff ..).mpr ⟨s,supported,rfl⟩
      have run := OAEPCachePair.law g B.time k.1 k.2 a b s r saddr u v hr hv cap
      simp [Function.comp_def,run,eq];split <;> simp
    · simp [event,hit,Set.preimage]
  · simp [PMF.mem_support_iff] at supported
    simp [supported]



noncomputable def snapshot (h : Params) (A : Machine 1) (x : Word) :=
  (A.runWith (fun q => ROM.hash h true q.2) x empty).map (fun z => rows z.2)

theorem extraction (g : Bool) (a b : ℕ) (h : Params) (A : Machine 1) (μ : PMF (Word × Word)) :
    let B := OAEPSnapshotMachine.machine h A
    ∃ i≤A.time,∃ j≤A.time,
      (μ.bind fun z => (snapshot h A z.1).map (z.2,·)).toOuterMeasure {p | represented g a b p.1 p.2} ≤
      ((A.time+1:ℕ):ℝ≥0∞)^2 *
        (μ.bind fun z => ((solver g B i j a b).run z.1).map (z.2,·)).toOuterMeasure {p | p.2=p.1} := by
  apply extract
  · intro x
    rw [OAEPSnapshotMachine.law,snapshot,PMF.map_comp]
    rfl
  · intro z _ s hs
    obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
    let meas := fun st : ROM.State => st.table.length
    have growth (q : Fin 1 × Word) (st : ROM.State) (_ : True) (v : Word × ROM.State)
        (hv : v∈(ROM.hash h true q.2 st).support) : True ∧ meas v.2≤meas st+1 :=
      ⟨trivial,OAEPTableGrowth.hash h true q.2 st v hv⟩
    have := (GGM.final_mono _ meas (fun _ => True) growth A z.1 empty trivial r hr).2
    simpa [rows,entries,empty,meas] using this

theorem uniform : ∃ K d : ℕ,∀ (g : Bool) (h : Params) (A : Machine 1) (i j a b : ℕ),
    i≤A.time → j≤A.time → (solver g (OAEPSnapshotMachine.machine h A) i j a b).cost≤
      K*(1+h.maxInput+h.outLen+A.cost+a+b)^d := by
  obtain ⟨C,e,hc⟩ := OAEPSnapshotCost.uniform
  obtain ⟨D,f,hd⟩ := OAEPCachePair.uniform
  refine ⟨500000*C*(D*(C+4)^f),(e+1)+(e+1)*f,?_⟩
  intro g h A i j a b hi hj
  let X := 1+h.maxInput+h.outLen+A.cost+a+b
  have one : 1≤X := by dsimp [X];omega
  have base : 1+h.maxInput+h.outLen+A.cost≤X := by dsimp [X];omega
  have lin : X≤X^(e+1) := Nat.le_self_pow (by omega) _
  let B := OAEPSnapshotMachine.machine h A
  have mc : B.cost≤C*X^(e+1) := (hc h A).trans (Nat.mul_le_mul_left C
    ((Nat.pow_le_pow_left base _).trans (Nat.pow_le_pow_right one (Nat.le_succ _))))
  have tc : B.time≤C*X^(e+1) := B.time_le_cost.trans mc
  have clock : A.time≤A.cost := by unfold Machine.cost;omega
  have rest : 1+i+j+a+b≤4*X := by dsimp [X];omega
  have cap : 1+B.time+i+j+a+b≤(C+4)*X^(e+1) := by rw [Nat.add_mul];omega
  apply (Machine.cost_andThenLin_le_mul ..).trans
  calc _ ≤ 500000*(C*X^(e+1))*(D*((C+4)*X^(e+1))^f) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ mc) ((hd g B.time i j a b).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)))
       _ = _ := by change _= _*X^((e+1)+(e+1)*f);rw [pow_add X (e+1) ((e+1)*f),pow_mul X (e+1) f,mul_pow];ring
end Foundations.OAEPCacheSolver
