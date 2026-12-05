import Definitions.Def_Foundations_OAEPPlusMaskRisk

/-! # Comparing the checksum step in actual OAEP+ and SAEP+ decryption
Compare honest validation with rejecting when the tag coordinate was
absent immediately before validation. Both executions still sample and
record the real hash answer. This makes the bound valid in the presence
of an arbitrary continuation observing the resulting state. -/
namespace Foundations.OAEPPlusReject
open Cslib Cslib.Probability Cslib.Interactive SigabaNeo ROM OAEPPlusROM
open scoped ENNReal

noncomputable def check (cached : Bool) (w : Widths) (key tag m : Word) : ROM.Game (Option Word) :=
  fun st => (call w false true w.tag key st).map fun a =>
    (if (cached && (st.table.lookup (false::true::key)).isNone) then none
     else if tag=a.1 then some m else none,a.2)

theorem check_risk {α : Type} (w : Widths) (key tag m : Word) (st : ROM.State)
    (cap : (false::true::key).length≤(params w).maxInput)
    (next : Option Word × ROM.State → PMF α) :
    CloseTo ((check false w key tag m st).bind next) ((check true w key tag m st).bind next)
      ((2:ℝ≥0∞)^w.tag)⁻¹ := by
  cases old : st.table.lookup (false::true::key) with
  | some raw =>
    have eq : check false w key tag m st=check true w key tag m st := by simp [check,old]
    rw [eq]; exact (CloseTo.refl _).mono zero_le
  | none =>
    simp only [check,old,PMF.bind_map]
    let μ := call w false true w.tag key st
    apply (CloseTo.bind_of_eq_on μ _ _ (Prod.fst ⁻¹' {tag}) ?_).mono
    · rw [←PMF.toOuterMeasure_map_apply]
      have law := OAEPMaskingROM.fresh (params w) false (true::key) w.tag st cap old
        (by simp [params] : w.tag≤(params w).outLen)
      change μ.map Prod.fst=uniformWord w.tag at law
      rw [law,PMF.toOuterMeasure_apply_singleton]
      simpa using BitString.uniformList_apply_le w.tag tag
    · intro a _ miss
      have ne : tag≠a.1 := fun eq => miss eq.symm
      simp [ne,Function.comp_def]

noncomputable def read (saep cached : Bool) (w : Widths) (x : Word) : ROM.Game (Option Word) := do
  if x.length≠w.msg+w.tag+w.seed then return none
  let s := x.take (w.msg+w.tag)
  let t := x.drop (w.msg+w.tag)
  if saep then
    let h ← call w false false (w.msg+w.tag) t
    let u := OTP.xorWord s h
    let m := u.take w.msg
    check cached w (m++t) (u.drop w.msg) m
  else
    let h ← call w true false w.seed s
    let r := OTP.xorWord t h
    let g ← call w false false w.msg r
    let m := OTP.xorWord (s.take w.msg) g
    check cached w (r++m) (s.drop w.msg) m

theorem actual (plusSA : Bool) (w : Widths) (x : Word) (st : ROM.State) :
    (if plusSA then saepUnpad w x st else unpad w x st)=read plusSA false w x st := by
  cases plusSA <;> simp [read,check,saepUnpad,unpad,StateT.bind,StateT.pure,bind,pure,
    PMF.map,Function.comp_def] <;> rfl

theorem risk {α : Type} (sa : Bool) (w : Widths) (x : Word) (st : ROM.State)
    (next : Option Word × ROM.State → PMF α) :
    CloseTo (((if sa then saepUnpad w x st else unpad w x st)).bind next)
      ((read sa true w x st).bind next) ((2:ℝ≥0∞)^w.tag)⁻¹ := by
  rw [actual]
  by_cases h : x.length=w.msg+w.tag+w.seed
  · have size := h
    cases sa <;> simp only [read,h,ne_eq,not_true_eq_false,ite_false,
      Bool.false_eq_true,ite_true,StateT.bind,bind,PMF.bind_bind]
    · apply CloseTo.bind_right; intro a _
      apply CloseTo.bind_right; intro b _
      apply check_risk
      simp [params,h];omega
    · apply CloseTo.bind_right; intro a _
      apply check_risk
      simp [params,h];omega
  · have eq : read sa false w x st=read sa true w x st := by simp [read,h]
    rw [eq];exact (CloseTo.refl _).mono zero_le

end Foundations.OAEPPlusReject
