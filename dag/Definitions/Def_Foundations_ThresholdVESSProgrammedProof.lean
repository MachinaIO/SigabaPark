import Definitions.Def_Foundations_ThresholdVESSFirstRound
import Definitions.Def_Foundations_ThresholdVESSDealerBatch
import Definitions.Def_Foundations_FiatShamirROMProgramming
import Definitions.Def_Foundations_Impl_CarterWegman

/-! Salted noninteractive VESS proofs in a programmable random oracle.
The hash input contains the public statement, the first commitment and an
independently sampled salt. The output retains the full shared oracle state. -/
namespace Foundations.ThresholdVESSProgrammedProof
open SigabaNeo Cslib Cslib.Probability ROM
open scoped ENNReal
noncomputable def head (proof : Word) := (decodeTuple 4 proof).getD 0 []
def addr (label t salt : Word) := encodeTuple [label,t,salt]
def reply (salt proof : Word) := encodeTuple [salt,proof]
noncomputable def write (h : ROM.Params) (label salt ch proof : Word) (s : ROM.State) : Word × ROM.State :=
  let x := addr label (head proof) salt
  if x.length≤h.maxInput then (reply salt proof,program (record false s x) x ch) else ([],s)

noncomputable def real {α : Type} (coins : PMF α) (commit : α → Word) (respond : α → Word → Word)
    (h : ROM.Params) (n : ℕ) (label : Word) (s : ROM.State) := coins.bind fun a =>
  (uniformWord n).bind fun salt =>
    let x := addr label (commit a) salt
    if x.length≤h.maxInput then (hash h false x s).map (fun cs => (reply salt (respond a cs.1),cs.2))
    else PMF.pure ([],s)

noncomputable def sim (draw : Word → PMF Word) (h : ROM.Params) (n : ℕ) (label : Word) (s : ROM.State) :=
  (uniformWord n).bind fun salt => (uniformWord h.outLen).bind fun ch =>
    (draw ch).map (fun proof => write h label salt ch proof s)

theorem one {α : Type} (coins : PMF α) (commit : α → Word) (respond : α → Word → Word)
    (consistent : ∀ a ch,head (respond a ch)=commit a)
    (h : ROM.Params) (n : ℕ) (label : Word) (s : ROM.State) :
    CloseTo (real coins commit respond h n label s)
      (sim (fun ch => coins.map (fun a => respond a ch)) h n label s)
      (s.table.length*((2:ℝ≥0∞)^n)⁻¹) := by
  let hybrid := coins.bind fun a => (uniformWord n).bind fun salt =>
    (uniformWord h.outLen).map fun ch => write h label salt ch (respond a ch) s
  have eq : hybrid=sim (fun ch => coins.map (fun a => respond a ch)) h n label s := by
    unfold hybrid sim
    rw [PMF.bind_comm coins (uniformWord n)]
    apply congrArg (PMF.bind _);funext salt
    simp only [←PMF.bind_pure_comp,PMF.bind_bind,PMF.pure_bind]
    rw [PMF.bind_comm coins (uniformWord h.outLen)]
    simp [Function.comp_def]
  rw [←eq]
  apply CloseTo.bind_right
  intro a _
  let x := addr label (commit a)
  let bad : Set Word := {salt | ∃ e∈s.table,e.1=x salt}
  apply (Interactive.CloseTo.bind_of_eq_on (uniformWord n) _ _ bad ?_).mono
  · apply RandomOracle.toOuterMeasure_exists_mem_fst_eq_le
    have inj : Function.Injective x := by
      intro a b he
      simpa using encodeTuple_injective he
    apply RandomOracle.map_comp_apply_le_of_injective (g:=id) inj
    intro b
    rw [PMF.map_id]
    by_cases h : b.length=n
    · exact (CarterWegman.uniformWord_apply h).le
    · simp [CarterWegman.uniformWord_apply_of_ne h]
  · intro salt _ good
    have fresh : s.table.lookup (x salt)=none := by
      cases hit : s.table.lookup (x salt) with
      | none => rfl
      | some w =>
        obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp hit
        exact (good ⟨(_,w),eq ▸ List.mem_append_right _ (List.mem_cons_self ..),rfl⟩).elim
    by_cases fit : (x salt).length≤h.maxInput
    · rw [if_pos fit,hash_fresh h false _ s fit fresh,PMF.map_comp]
      simp [write,consistent,←show addr label (commit a)=x from rfl,fit,x] at *
      rfl
    · rw [if_neg fit]
      simp [write,consistent,show ¬(addr label (commit a) salt).length≤h.maxInput from fit]
      exact (PMF.map_const ..).symm

end Foundations.ThresholdVESSProgrammedProof
