import Definitions.Def_Foundations_DHROMChallengeInversion

/-! # Query loss for an actual clocked DH challenge inverter
A single fixed log position suffices across both challenge exponents and
all private coins. The polynomial cost includes recording, two nested frame
selections, and the additional decision ports. -/
namespace Foundations.DHROMQueryLoss
open SigabaNeo Cslib ROM ROMKDF DLog DHSigncryptionROM DHROMChallengeInversion
open scoped ENNReal
theorem sizeOfLog (h : ROM.Params) (G : GroupDesc) (A : Machine 1) (r : Row) (hr : r∈(rows h A G).support) :
    r.2.2.length≤A.time := by
  simp only [rows,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hr
  obtain ⟨a,_,b,_,l,hl,rfl⟩ := hr
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hl
  exact log_length h A _ _ (Turing.MultiTapePTM.query_bounds_runOracle ..).1 z hz

theorem loss (h : ROM.Params) (G : GroupDesc) (A : Machine 1)
    (pre post : ℕ → ℕ → List Word) (slot : ℕ) (field : ∀ a b,(pre a b).length=slot) :
    ∃ j≤A.time,
      prob (rows h A G) (fun r => coordinateAt G pre post r ∈ r.2.2) ≤
      A.time * prob (challenge G (fun _ b _ => b) (DHROMChallengeInversion.unary h A j slot)) (fun z => z.1=z.2) := by
  classical
  let μ := rows h A G
  let E := fun j : ℕ => {r : Row | r.2.2[j]?=some (coordinateAt G pre post r)}
  let value := fun j => μ.toOuterMeasure (E j)
  obtain ⟨j,hj,best⟩ := (Finset.range (A.time+1)).exists_max_image value (by simp)
  refine ⟨j,by simpa using Finset.mem_range.mp hj,?_⟩
  have u : μ.toOuterMeasure {r | coordinateAt G pre post r∈r.2.2} ≤ μ.toOuterMeasure (⋃ i : Fin A.time, E i) := by
    apply μ.toOuterMeasure_mono
    rintro r ⟨hit,supp⟩
    obtain ⟨n,hn,eq⟩ := List.getElem_of_mem hit
    have cap := sizeOfLog h G A r supp
    exact Set.mem_iUnion.mpr ⟨⟨n,by omega⟩,by simp [E,hn,eq]⟩
  have v : μ.toOuterMeasure {r | coordinateAt G pre post r∈r.2.2} ≤ (A.time:ℝ≥0∞)*value j := calc
    _ ≤ _ := u
    _ ≤ ∑' i : Fin A.time, μ.toOuterMeasure (E i) := MeasureTheory.measure_iUnion_le _
    _ ≤ ∑' _ : Fin A.time, value j := tsum_le_tsum fun i => best i (Finset.mem_range.mpr (by omega))
    _ = _ := by simp
  have fin := Probability.PMF.toOuterMeasure_ne_top μ (E j)
  have hv := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) fin) v
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (extracted h G A pre post slot field j) (by positivity))

theorem second (M N : Machine) : N.cost ≤ (M.andThenLin N).cost := by
  have states : N.states ≤ (M.andThenLin N).states := by rw [Machine.states_andThenLin];omega
  have tapes : N.tapes ≤ (M.andThenLin N).tapes := by simp;omega
  have time : N.time ≤ (M.andThenLin N).time := by rw [Machine.time_andThenLin];omega
  unfold Machine.cost Machine.descLen Machine.entryBits
  gcongr
  exact Nat.size_le_size states

theorem onePort (M : Machine) : (ReceiverDHReduction.machine M).cost≤7*M.cost := by
  let D := 6*M.states*3^M.tapes
  change M.time+D*3*(4+4*M.tapes+4+1+Nat.size M.states) ≤ 7*(M.time+D*1*(4+4*M.tapes+0+0+Nat.size M.states))
  nlinarith [Nat.zero_le (D*M.tapes),Nat.zero_le (D*Nat.size M.states)]

theorem uniform : ∃ K d : ℕ,∀ (h : ROM.Params) (A : Machine 1) (j slot : ℕ), j≤A.time →
    (DHROMChallengeInversion.unary h A j slot).cost+(binary h A j slot).cost≤K*(1+h.maxInput+h.outLen+A.cost+slot)^d := by
  obtain ⟨C,e,base⟩ := RecorderCost.both
  refine ⟨42*500000*GGMHM.KM*(100)^2*C, e+8,?_⟩
  intro h A j slot hj
  let Z := 1+h.maxInput+h.outLen+A.cost+slot
  have pos : 1≤Z := by dsimp [Z];omega
  have time : A.time≤A.cost := by unfold Machine.cost;omega
  have atz : A.time≤Z := by dsimp [Z];omega
  have sl : slot+1≤Z := by dsimp [Z];omega
  have logcap : LogPort.cap A.time ≤ 3*Z^2 := by
    unfold LogPort.cap
    calc
      _ ≤ Z*(3*Z) := Nat.mul_le_mul atz (by omega)
      _ = _ := by ring
  have z1 : Z≤Z^2 := Nat.le_self_pow (by decide) _
  have z2 : Z^2≤Z^3 := Nat.pow_le_pow_right pos (by decide)
  have sub : (Recorder.core h A).cost≤(Recorder.machine h A).cost := second .. 
  have cc := SlotTape.single_cost (Recorder.core h A) j
  have cc' : (SlotTape.single (Recorder.core h A) j).cost≤C*Z^e := by
    apply cc.trans
    apply le_trans _ ((base h A).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [Z];omega) e)))
    have x : 1+(Recorder.core h A).cost+j≤1+(Recorder.machine h A).cost+A.time := by omega
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x 5)).trans (Nat.le_add_left ..)
  have term : LogPort.cap A.time+(slot+1)*(8*LogPort.cap A.time+14)+1 ≤ 100*Z^3 := by
    have zsq : 1≤Z^2 := Nat.one_le_pow _ _ pos
    have w := Nat.mul_le_mul sl (show 8*LogPort.cap A.time+14≤38*Z^2 by omega)
    rw [show Z*(38*Z^2)=38*Z^3 by ring] at w
    omega
  have part := (SlotTape.cost (LogPort.cap A.time) slot).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left term 2))
  have close := (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 cc') part)
  have uw := onePort (word h A j slot)
  have bw := ReceiverDHReduction.cost (DHROMChallengeInversion.unary h A j slot)
  have wcost : (word h A j slot).cost ≤ 500000*(C*Z^e)*(GGMHM.KM*(100*Z^3)^2) := close
  have U : (DHROMChallengeInversion.unary h A j slot).cost ≤ 7*(word h A j slot).cost := uw
  have B : (binary h A j slot).cost ≤ 5*(DHROMChallengeInversion.unary h A j slot).cost := bw
  change _≤_*Z^_
  calc
    _ ≤ 42*(word h A j slot).cost := by omega
    _ ≤ 42*(500000*(C*Z^e)*(GGMHM.KM*(100*Z^3)^2)) := Nat.mul_le_mul_left _ wcost
    _ = (42*500000*GGMHM.KM*100^2*C)*Z^(e+6) := by rw [pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by omega))
end Foundations.DHROMQueryLoss
