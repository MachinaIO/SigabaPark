import Definitions.Def_Foundations_DHROMMixedLogBound
import Definitions.Def_Foundations_DHROMAdaptiveIdentityHit

/-! # Interactive DH inversion from an adaptively chosen identity and hash query
The reduction receives the challenge pair at runtime and gives its client both
a private ROM and the challenger's live decision ports. Two bounded parsers
extract the guessed query and the field carrying the shared element. -/
namespace Foundations.DHROMLiveHit
open SigabaNeo Cslib ROM DLog ROMKDF DHSigncryptionROM
open DHROMChallengeInversion (Row)
open DHROMAdaptiveIdentityHit (found foundAt)
open scoped ENNReal
variable {k : ℕ}
noncomputable def decode (T j slot : ℕ) :=
  (SlotTape.machine (LogPort.cap T) j).andThenLin (SlotTape.machine (LogPort.cap T) slot)
noncomputable def inverter (h : ROM.Params) (A : Machine (k+1)) (j slot : ℕ) :=
  DHROMLiveExtraction.machine h (decode A.time j slot) A
noncomputable def rows (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ)
    (A : Machine (k+1)) : PMF Row :=
  G.expLaw.bind fun a => G.expLaw.bind fun b =>
    (A.runWith (DHROMDecisionHash.host (ROM.hash h true) (DHROMDecisionAdversary.decision G (e a b)))
      (encodeTuple [G.elt a,G.elt b]) (empty,())).map fun z => (a,b,z.2.1.publicLog)
noncomputable def attempt (G : GroupDesc) (T j slot : ℕ) (r : Row) :=
  ((decode T j slot).run (encodeTuple r.2.2)).map fun w => (w,shared G r.1 r.2.1)

theorem game (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ)
    (A : Machine (k+1)) (j slot : ℕ) :
    challenge G e (inverter h A j slot) = (rows h G e A).bind (attempt G A.time j slot) := by
  rw [inverter,DHROMLiveExtraction.game]
  simp only [DHROMLiveExtraction.experiment,rows,PMF.bind_bind,PMF.bind_map,Function.comp_apply,attempt]
  rfl

theorem limits (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ)
    (A : Machine (k+1)) (r : Row) (hr : r∈(rows h G e A).support) :
    r.2.2.length≤A.time ∧ (encodeTuple r.2.2).length≤LogPort.cap A.time := by
  simp only [rows,PMF.mem_support_map_iff,PMF.mem_support_bind_iff] at hr
  obtain ⟨a,_,b,_,z,hz,rfl⟩ := hr
  exact DHROMMixedLogBound.sizes h A _ _ () z hz

theorem extracted (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ)
    (A : Machine (k+1)) (slot j : ℕ) :
    prob (rows h G e A) (foundAt G slot j) ≤ prob (challenge G e (inverter h A j slot)) (fun z => z.1=z.2) := by
  rw [game]
  let μ := rows h G e A
  let E := foundAt G slot j
  have t := Probability.PMF.toOuterMeasure_bind_ge_mul μ (attempt G A.time j slot) {r | E r}
    {z | z.1=z.2} (s₁:=prob μ E) (s₂:=1) (by positivity) le_rfl
  rw [mul_one] at t
  apply t
  rintro ⟨a,b,l⟩ hm ⟨pre,post,field,hit⟩
  change l[j]?=some (encodeTuple (pre++shared G a b::post)) at hit
  have bound := (limits h G e A (a,b,l) hm).2
  have item := (SchnorrID.length_le_encodeTuple_of_mem (List.mem_of_getElem? hit)).trans bound
  have get : l.getD j []=encodeTuple (pre++shared G a b::post) := by simp [List.getD_eq_getElem?_getD,hit]
  change 1 ≤ prob (((decode A.time j slot).run (encodeTuple l)).map _) _
  rw [decode,Machine.run_andThenLin,SlotTape.law _ _ _ bound,PMF.pure_bind,get,SlotTape.law _ _ _ item,PMF.pure_map]
  simp [prob,←field,List.getD_eq_getElem?_getD]

theorem loss (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ) (A : Machine (k+1))
    (slot : ℕ) :
    ∃ j≤A.time,
      prob (rows h G e A) (found G slot) ≤
      A.time * prob (challenge G e (inverter h A j slot)) (fun z => z.1=z.2) := by
  classical
  let μ := rows h G e A
  let E := fun j : ℕ => {r : Row | foundAt G slot j r}
  let value := fun j => μ.toOuterMeasure (E j)
  obtain ⟨j,hj,best⟩ := (Finset.range (A.time+1)).exists_max_image value (by simp)
  refine ⟨j,by simpa using Finset.mem_range.mp hj,?_⟩
  have u : μ.toOuterMeasure {r | found G slot r} ≤ μ.toOuterMeasure (⋃ i : Fin A.time, E i) := by
    apply μ.toOuterMeasure_mono
    rintro r ⟨hit,supp⟩
    obtain ⟨pre,post,field,hq⟩ := hit
    obtain ⟨n,hn,eq⟩ := List.getElem_of_mem hq
    have cap := (limits h G e A r supp).1
    exact Set.mem_iUnion.mpr ⟨⟨n,by omega⟩,⟨pre,post,field,by simp [hn,eq]⟩⟩
  have v : μ.toOuterMeasure {r | found G slot r} ≤ (A.time:ℝ≥0∞)*value j := calc
    _ ≤ _ := u
    _ ≤ ∑' i : Fin A.time, μ.toOuterMeasure (E i) := MeasureTheory.measure_iUnion_le _
    _ ≤ ∑' _ : Fin A.time, value j := tsum_le_tsum fun i => best i (Finset.mem_range.mpr (by omega))
    _ = _ := by simp
  have fin := Probability.PMF.toOuterMeasure_ne_top μ (E j)
  have hv := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) fin) v
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (extracted h G e A slot j) (by positivity))

end Foundations.DHROMLiveHit
