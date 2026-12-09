import Definitions.Def_Foundations_RSATDF_MachFSI_S
import Definitions.Def_Foundations_BLSGroupROM

/-! # Clocked sampling of BLS simulator scalars and marking indices

A single tape program takes the modulus as data and keeps the first
in-range word in a bounded list of fair-bit candidates. On timeout its
output is zero. The same program samples masks modulo q and the marking
index modulo Q+1, including Q=0. -/
namespace Foundations.BLSBoundedSampler
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog RSATDF RSATDF.FSI SchnorrM RSA
open scoped ENNReal

def header : TDF.Params := ⟨0⟩
def input (w n : ℕ) := encodeTuple [TDF.paramsWord header,toBits w n]
def word (w x : ℕ) := encodeTuple [toBits w x]

noncomputable def machine (w t : ℕ) : Machine :=
  machB (w*t) (FSI.setupS w t (Fpw header)) FSI.coreS (postS w) (nS header w)

noncomputable def scan (w n t : ℕ) :=
  tryLoop (uniformBelow (2^w)) (Finset.range n) t

noncomputable def draws (w n t : ℕ) := (scan w n t).map (fun x => x.getD 0)

theorem run (w t n : ℕ) (hw : 1 ≤ w) (hn : n < 2^w) :
    (machine w t).run (input w n) = (draws w n t).map (word w) := by
  rw [machine,run_machB (shape_S header w t),List.take_of_length_le (by
    simp [input,encodeTuple_cons,encodeTuple_nil,length_frame,nS,Fpw];omega)]
  unfold input
  rw [map_congr_support' _ (fun u hu => out_S w t n (Fpw header)
    (TDF.paramsWord header) rfl hw hn u (BitString.length_of_mem_support_uniformList hu))]
  change ((BitString.uniformList (w*t)).map ((fun ox : Option ℕ => word w (ox.getD 0)) ∘
      MachineLemmas.firstGood w val (Finset.range n) t)) = _
  rw [←PMF.map_comp,MachineLemmas.map_firstGood,MachineLemmas.uniformBelow_two_pow]
  simp [draws,scan,PMF.map_comp,Function.comp_def]

theorem uniform_cost : ∃ C d : ℕ, ∀ w t, (machine w t).cost ≤ C*(w+t+1)^d := by
  refine ⟨costF,8,?_⟩
  intro w t
  let X := w+t+1
  have hF := Fpw_eq header
  have ht : w*t ≤ X^2 := by
    rw [sq]; exact Nat.mul_le_mul (by dsimp [X];omega) (by dsimp [X];omega)
  have hx : X ≤ X^2 := Nat.le_self_pow (by decide) X
  have hY : nS header w + AS header w t + BF w + 2 ≤ 100*X^2 := by
    simp only [nS,AS,BF,sq,header] at *; dsimp [X] at *; omega
  have hZ : 60*AS header w t + 60*BF w + 62000+nS header w+5 ≤ 70000*X^2 := by
    simp only [nS,AS,BF,sq,header] at *; dsimp [X] at *; omega
  have h := cost_assembly (SchnorrImpl.mach_cost_le (shape_S header w t) size_coreS _ _ _ hY hZ) rfl
  rw [←pow_mul] at h
  exact h

theorem timeout (n t : ℕ) (hn : 0<n) :
    scan (n.log2+1) n t none ≤ ENNReal.ofReal ((1/2:ℝ)^t) := by
  let M := 2^(n.log2+1)
  have hm : 0<M := by dsimp [M]; positivity
  have upper : M ≤ 2*n := by simpa [M,pow_succ,Nat.mul_comm] using Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega : n ≠ 0))
  have c := card_mul_add_rejMass (uniformBelow M) (Finset.range n) ((M:ℝ≥0∞)⁻¹)
    (fun a ha => uniformBelow_apply_of_lt ((Finset.mem_range.mp ha).trans Nat.lt_log2_self))
  rw [Finset.card_range] at c
  have fin : (n:ℝ≥0∞)*(M:ℝ≥0∞)⁻¹ ≠ ⊤ := by finiteness
  have rej : rejMass (uniformBelow M) (Finset.range n) = 1 - (n:ℝ≥0∞)*(M:ℝ≥0∞)⁻¹ :=
    ENNReal.eq_sub_of_add_eq fin (by rw [add_comm];exact c)
  rw [scan,tryLoop_none]
  change (rejMass (uniformBelow M) (Finset.range n))^t ≤ _
  rw [rej]
  apply pow_defect_le _ M hm _ (by norm_num) _ t
  have hm' : (0:ℝ)<M := by exact_mod_cast hm
  have hu : (M:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast upper
  rw [sub_le_iff_le_add,←sub_le_iff_le_add',le_div_iff₀ hm'];linarith

end Foundations.BLSBoundedSampler
