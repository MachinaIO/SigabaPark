import Definitions.Def_Foundations_DHROMHitBits

/-! # Hash hits for identities selected after seeing the public ROM
All fields other than the challenge shared secret are existential inside
the event. They can depend on the entire transcript. A single native
inverter index works across all these choices and all challenge exponents. -/
namespace Foundations.DHROMAdaptiveIdentityHit
open SigabaNeo Cslib ROM ROMKDF DLog DHSigncryptionROM DHROMChallengeInversion
open scoped ENNReal
def foundAt (G : GroupDesc) (slot j : ℕ) (r : Row) : Prop :=
  ∃ pre post : List Word,pre.length=slot ∧ r.2.2[j]?=some (encodeTuple (pre++shared G r.1 r.2.1::post))
def found (G : GroupDesc) (slot : ℕ) (r : Row) : Prop :=
  ∃ pre post : List Word,pre.length=slot ∧ encodeTuple (pre++shared G r.1 r.2.1::post)∈r.2.2

theorem extracted (h : ROM.Params) (G : GroupDesc) (A : Machine 1)
    (slot j : ℕ) :
    let μ := rows h A G
    prob μ (foundAt G slot j) ≤
      prob (challenge G (fun _ b _ => b) (DHROMChallengeInversion.unary h A j slot)) (fun z => z.1=z.2) := by
  intro μ
  rw [(games h G A j slot).1]
  let E := foundAt G slot j
  have t := Probability.PMF.toOuterMeasure_bind_ge_mul μ (attempt G A.time j slot) {r | E r}
    {z | z.1=z.2} (s₁:=prob μ E) (s₂:=1) (by positivity) le_rfl
  rw [mul_one] at t
  apply t
  rintro ⟨a,b,l⟩ hm yes
  obtain ⟨pre,post,field,hit⟩ := yes
  change l[j]?=some (encodeTuple (pre++shared G a b::post)) at hit
  have mem := List.mem_of_getElem? hit
  have supp : l∈(logLaw h A (encodeTuple [G.elt a,G.elt b])).support := by
    simp only [μ,rows,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hm
    obtain ⟨_,_,_,_,_,hl,eq⟩ := hm
    cases eq
    exact hl
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp supp
  have bound : (encodeTuple (pre++shared G a b::post)).length≤LogPort.cap A.time :=
    (SchnorrID.length_le_encodeTuple_of_mem mem).trans (LogPort.log_word_bound h A _ z hz)
  have get : z.2.publicLog.getD j []=encodeTuple (pre++shared G a b::post) := by
    simp [List.getD_eq_getElem?_getD,hit]
  simp only [attempt,get]
  rw [SlotTape.law _ _ _ bound,PMF.pure_map]
  simp [←field,List.getD_eq_getElem?_getD]

theorem loss (h : ROM.Params) (G : GroupDesc) (A : Machine 1)
    (slot : ℕ) :
    ∃ j≤A.time,
      prob (rows h A G) (found G slot) ≤
      A.time * prob (challenge G (fun _ b _ => b) (DHROMChallengeInversion.unary h A j slot)) (fun z => z.1=z.2) := by
  classical
  let μ := rows h A G
  let E := fun j : ℕ => {r : Row | foundAt G slot j r}
  let value := fun j => μ.toOuterMeasure (E j)
  obtain ⟨j,hj,best⟩ := (Finset.range (A.time+1)).exists_max_image value (by simp)
  refine ⟨j,by simpa using Finset.mem_range.mp hj,?_⟩
  have u : μ.toOuterMeasure {r | found G slot r} ≤ μ.toOuterMeasure (⋃ i : Fin A.time, E i) := by
    apply μ.toOuterMeasure_mono
    rintro r ⟨hit,supp⟩
    obtain ⟨pre,post,field,hq⟩ := hit
    obtain ⟨n,hn,eq⟩ := List.getElem_of_mem hq
    have cap := DHROMQueryLoss.sizeOfLog h G A r supp
    exact Set.mem_iUnion.mpr ⟨⟨n,by omega⟩,⟨pre,post,field,by simp [hn,eq]⟩⟩
  have v : μ.toOuterMeasure {r | found G slot r} ≤ (A.time:ℝ≥0∞)*value j := calc
    _ ≤ _ := u
    _ ≤ ∑' i : Fin A.time, μ.toOuterMeasure (E i) := MeasureTheory.measure_iUnion_le _
    _ ≤ ∑' _ : Fin A.time, value j := tsum_le_tsum fun i => best i (Finset.mem_range.mpr (by omega))
    _ = _ := by simp
  have fin := Probability.PMF.toOuterMeasure_ne_top μ (E j)
  have hv := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) fin) v
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (extracted h G A slot j) (by positivity))

theorem bound : ∃ K d : ℕ,∀ (h : ROM.Params) (G : GroupDesc) (bits : ℕ) (A : Machine 1)
    (slot : ℕ),
    ICDH G bits ∨ I2CDH G bits →
    WinBits bits (A.time*(K*(1+h.maxInput+h.outLen+A.cost+slot)^d))
      (prob (rows h A G) (found G slot)) := by
  obtain ⟨K,d,cost⟩ := DHROMQueryLoss.uniform
  refine ⟨K,d,?_⟩
  intro h G bits A slot hard
  obtain ⟨j,hj,w⟩ := loss h G A slot
  have budget := cost h A j slot hj
  let U := DHROMChallengeInversion.unary h A j slot
  let V := binary h A j slot
  let g := challenge G (fun _ b _ => b) U
  have wl : (2:ℝ)^bits*prob g (fun z => z.1=z.2) ≤ (K*(1+h.maxInput+h.outLen+A.cost+slot)^d : ℕ) := by
    rcases hard with H|H
    · exact (H U).trans (by exact_mod_cast Nat.le_trans (Nat.le_add_right ..) budget)
    · have eq := games h G A j slot
      have z := H V
      unfold WinBits at z
      change _ * prob (challenge G _ (binary h A j slot)) _ ≤ _ at z
      rw [eq.2,←eq.1] at z
      exact z.trans (by exact_mod_cast Nat.le_trans (Nat.le_add_left ..) budget)
  unfold WinBits
  push_cast
  push_cast at wl
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left w (by positivity : 0≤(2:ℝ)^bits)
    _ = (A.time:ℝ)*((2:ℝ)^bits*prob g (fun z => z.1=z.2)) := by dsimp [g,U]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left wl (by positivity)
end Foundations.DHROMAdaptiveIdentityHit
