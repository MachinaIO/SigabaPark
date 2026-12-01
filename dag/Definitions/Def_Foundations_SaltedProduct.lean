import Definitions.Def_Foundations_SaltedCompletion
import CslibFrontier.Probability.PMF.EventBind

/-! # Direct product of bounded salted inversion trials
A trial may choose a new private random adaptive plan even when all trials use
the same advice and the same hash table. Conditional completion reveals at most
T+1 more entries in a trial, counting the challenge and the T probes. -/
namespace Foundations.SaltedTrace
open Cslib.Probability.PMF
variable {D S Y R A : Type} [Fintype D] [Fintype S] [Fintype Y]
  [Nonempty D] [Nonempty S] [Nonempty Y] [DecidableEq D] [DecidableEq S] [DecidableEq Y]

def matched (s : S) (y : Y) (tr : Cache D S Y) := tr.any (fun z => decide (z.1.2=s ∧ z.2=y))

theorem matched_iff (s : S) (y : Y) (tr : Cache D S Y) :
    matched s y tr=true ↔ ∃ x, ((x,s),y)∈tr := by
  simp only [matched,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨x,u⟩,v⟩,h,rfl,rfl⟩; exact ⟨x,h⟩
  · rintro ⟨x,h⟩; exact ⟨_,h,rfl,rfl⟩

noncomputable def visible (next : Y → S → Plan D S Y) (T : ℕ) (H : D × S → Y) :=
  (uniformOfFintype S).bind fun s => (uniformOfFintype D).map fun x =>
    let y := H (x,s)
    matched s y (eager (next y s) H [] T)

def result (next : Y → S → Plan D S Y) (c : Cache D S Y) (s : S) (x : D)
    (y : Y) (bs : List Y) :=
  let t := (c.lookup (x,s)).getD y
  let seed := ((x,s),t)::c
  let tr := trace (next t s) seed [] bs
  (matched s t tr,tr.reverse++seed)

noncomputable def step (next : Y → S → Plan D S Y) (T : ℕ) (c : Cache D S Y) :=
  (uniformOfFintype S).bind fun s => (uniformOfFintype D).bind fun x =>
    (uniformOfFintype Y).bind fun y => (coins Y T).map (result next c s x y)

theorem step_complete (next : Y → S → Plan D S Y) (T : ℕ) (c : Cache D S Y)
    (cont : Bool → (D × S → Y) → PMF A) :
    (table c).bind (fun H => (visible next T H).bind fun b => cont b H) =
      (step next T c).bind fun z => (table z.2).bind (cont z.1) := by
  unfold visible step
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_apply]
  rw [PMF.bind_comm (table c) (uniformOfFintype S)]
  apply congrArg (PMF.bind _); funext s
  rw [PMF.bind_comm (table c) (uniformOfFintype D)]
  apply congrArg (PMF.bind _); funext x
  let f := fun y (H : D × S → Y) => cont (matched s y (eager (next y s) H [] T)) H
  change (table c).bind (fun H => f (H (x,s)) H) = _
  rw [split_table c (x,s) f]
  apply congrArg (PMF.bind _); funext y
  let t := (c.lookup (x,s)).getD y
  exact expose (next t s) (((x,s),t)::c) [] T (fun tr H => cont (matched s t tr) H)

theorem size_step (next : Y → S → Plan D S Y) (T : ℕ) (c : Cache D S Y) (z : Bool × Cache D S Y)
    (hz : z ∈ (step next T c).support) : z.2.length=c.length+T+1 := by
  obtain ⟨s,_,hs⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨x,_,hx⟩ := (PMF.mem_support_bind_iff ..).mp hs
  obtain ⟨y,_,hy⟩ := (PMF.mem_support_bind_iff ..).mp hx
  obtain ⟨bs,hb,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  simp [result,length_trace,coins_len T bs hb,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

theorem step_bound (next : Y → S → Plan D S Y) (T : ℕ) (c : Cache D S Y) :
    (((step next T c).map Prod.fst) true).toReal ≤
      ((c.length:ℝ)/Fintype.card S+T)*((Fintype.card D:ℝ)⁻¹+(Fintype.card Y:ℝ)⁻¹) := by
  classical
  have eq : (step next T c).map Prod.fst = (coins Y T).bind (trial next c) := by
    unfold step trial fixedTrial
    simp only [PMF.map_bind,PMF.map_comp,Function.comp_def]
    rw [PMF.bind_comm (coins Y T) (uniformOfFintype S)]
    apply congrArg (PMF.bind _); funext s
    rw [PMF.bind_comm (coins Y T) (uniformOfFintype Y),PMF.bind_comm (uniformOfFintype D) (uniformOfFintype Y)]
    apply congrArg (PMF.bind _); funext y
    simp only [PMF.map]
    rw [PMF.bind_comm (coins Y T) (uniformOfFintype D)]
    apply congrArg (PMF.bind _); funext x
    apply congrArg (PMF.bind _); funext bs
    change PMF.pure (result next c s x y bs).1 = PMF.pure (decide _)
    apply congrArg PMF.pure
    apply Bool.eq_iff_iff.mpr
    rw [@decide_eq_true_eq (Win next c s bs y x) (Classical.propDecidable _)]
    let t := (c.lookup (x,s)).getD y
    exact matched_iff (D:=D) s t (trace (next t s) (((x,s),t)::c) [] bs)
  rw [eq]
  let b := ((c.length:ℝ)/Fintype.card S+T)*((Fintype.card D:ℝ)⁻¹+(Fintype.card Y:ℝ)⁻¹)
  have pos : 0≤b := by dsimp [b]; positivity
  apply (ENNReal.toReal_le_of_le_ofReal pos)
  apply bind_apply_le_on_support
  intro bs hb
  have h := trial_bound next c bs
  rw [coins_len T bs hb] at h
  exact (ENNReal.le_ofReal_iff_toReal_le ((trial next c bs).apply_ne_top true) pos).mpr h

end Foundations.SaltedTrace
