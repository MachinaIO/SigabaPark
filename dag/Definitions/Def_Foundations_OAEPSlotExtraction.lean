import Definitions.Def_Foundations_ROMKDFRecorderCost
import Definitions.Def_Foundations_OAEPCandidateTape

/-! # Native extraction of a tagged public hash address
A clocked single-port client is simulated once with a shared lazy oracle.
The machine selects a public query from that same execution and removes a
fixed prefix. For guarded OAEP the right-mask prefix has length one. In
SAEP+ the mask address uses two bits and the checksum address additionally
contains the message before the low block. -/
namespace Foundations.OAEPSlotExtraction
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM ROMKDF GGMHM GlueP

def strip (k : ℕ) : Prog 42 := dropL 0 k ⨾ .prim (.copy 41 0)
noncomputable def slot (p : ROM.Params) (A : Machine 1) (j : ℕ) := SlotTape.single (Recorder.machine p A) j
noncomputable def machine (p : ROM.Params) (A : Machine 1) (j k : ℕ) :=
  let B := slot p A j
  B.andThenLin (pM (strip k) B.time)

theorem law (p : ROM.Params) (A : Machine 1) (j k : ℕ) (leak : Word) :
    (machine p A j k).run (encodeTuple [ROMKDF.paramsWord p,leak]) =
      (simulatedList p A leak).map (fun l => (l.getD j []).drop k) := by
  let B := slot p A j
  have h := SlotTape.selects p A (Recorder.machine p A) (Recorder.records p A) j leak
  change B.run _=_ at h
  rw [machine,Machine.run_andThenLin,h,PMF.bind_map,PMF.map]
  apply Probability.PMF.bind_congr_on_support
  intro l hl
  have fit : (l.getD j []).length≤B.time := by
    apply ElGamalM.length_le_time_of_mem B (encodeTuple [ROMKDF.paramsWord p,leak])
    rw [h];exact (PMF.mem_support_map_iff ..).mpr ⟨l,hl,rfl⟩
  change (pM (strip k) B.time).run _ = _
  rw [run_pM (strip k) ⟨lf_dropL ..,trivial⟩ (Bool.and_eq_true_iff.mpr ⟨cf_dropL ..,rfl⟩) _ _ fit]
  simp [strip,run_seq,run_prim,Prim.apply,run_dropL,inputStore,Function.comp_def]

theorem uniform : ∃ K d : ℕ,∀ (p : ROM.Params) (A : Machine 1) (j k : ℕ),j≤A.time →
    (machine p A j k).cost≤K*(1+p.maxInput+p.outLen+A.cost+k)^d := by
  obtain ⟨C,e,h⟩ := RecorderCost.both
  refine ⟨500000*C*KM*(C+4)^2,3*(e+1),?_⟩
  intro p A j k hj
  let X := 1+p.maxInput+p.outLen+A.cost+k
  have base : 1+p.maxInput+p.outLen+A.cost≤X := by dsimp [X];omega
  have one : 1≤X := by dsimp [X];omega
  have xp : X≤X^(e+1) := Nat.le_self_pow (by omega) _
  have ap : X^e≤X^(e+1) := Nat.pow_le_pow_right one (by omega)
  have hslot : (slot p A j).cost≤C*X^(e+1) := by
    apply (SlotTape.single_cost ..).trans
    calc _ ≤ (500000*KM*24^2)*(1+(Recorder.machine p A).cost+A.time)^5 := by gcongr
         _ ≤ C*(1+p.maxInput+p.outLen+A.cost)^e := (Nat.le_add_left ..).trans (h p A)
         _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left base _).trans ap)
  let B := slot p A j
  have ht := B.time_le_cost.trans hslot
  have extra : k+3 ≤ 4*X^(e+1) := by
    have : k≤X := by dsimp [X];omega
    omega
  have hs : B.time+pcount (strip k)+1≤(C+4)*X^(e+1) := by
    simp only [strip,pcount,pcount_dropL];rw [Nat.add_mul];omega
  apply (Machine.cost_andThenLin_le_mul ..).trans
  calc _ ≤ 500000*(C*X^(e+1))*(KM*((C+4)*X^(e+1))^2) := by
          gcongr
          · exact (cost_pM_le (strip k) ⟨lf_dropL ..,trivial⟩ _).trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
       _ = _ := by change _ = _ * X^(3*(e+1));rw [Nat.mul_comm 3, pow_mul];ring

end Foundations.OAEPSlotExtraction
