import CslibFrontier.Languages.Probabilistic.RandomPermutation
import CslibFrontier.Languages.Probabilistic.UntilBad.ChooseTwo
import CslibFrontier.Crypto.Primitives.Hash.Sponge
import Mathlib.Tactic

/-! # Birthday bounds on fresh replies to adaptive bidirectional permutation queries -/
namespace Foundations.SpongeSampling
open Cslib Cslib.Probability Cslib.RandomPermutation Cslib.OracleComp
open scoped ENNReal
variable {X Y T : Type} [Fintype X] [Nonempty X] [DecidableEq X]
abbrev Program (X T : Type) := OracleComp (PermOracleSpec X) T
abbrev Entry (X : Type) := PermQuery X × X

def edge (q : PermQuery X) (x : X) := PermQuery.toCacheEntry ⟨q,x⟩

/-- Remove all redundant queries, keeping their replies available to the caller. -/
def clean : Program X T → Cache X → Program X T
  | .pure z,_ => .pure z
  | .liftBind q k,c => match cachedAnswer c q with
    | some x => clean (k x) c
    | none => .liftBind q (fun x => clean (k x) (edge q x::c))

def fresh : Program X T → Cache X → Prop
  | .pure _,_ => True
  | .liftBind q k,c => cachedAnswer c q = none ∧ ∀ x, fresh (k x) (edge q x::c)

theorem clean_fresh (p : Program X T) (c : Cache X) : fresh (clean p c) c := by
  induction p generalizing c with
  | pure => trivial
  | liftBind q k ih => simp only [clean]; split <;> simp_all [fresh]

def logged : Program X T → List (Entry X) → Program X (T × List (Entry X))
  | .pure z,s => .pure (z,s)
  | .liftBind q k,s => .liftBind q (fun x => logged (k x) ((q,x)::s))

noncomputable def iid (p : Program X T) := interpret (fun _ : PermQuery X => PMF.uniformOfFintype X) p

theorem logged_budget {p : Program X T} {n : ℕ} (hn : IsQueryBounded p n) (s : List (Entry X)) :
    IsQueryBounded (logged p s) n := by
  induction hn generalizing s with
  | pure => constructor
  | liftBind q k h a ih => exact .liftBind q _ h (fun x => ih x _)

theorem clean_budget {p : Program X T} {n : ℕ} (hn : IsQueryBounded p n) (c : Cache X) :
    IsQueryBounded (clean p c) n := by
  induction hn generalizing c with
  | pure => constructor
  | liftBind q k h a ih =>
    change IsQueryBounded (clean (.liftBind q k) c) (h+1)
    simp only [clean]; split
    · exact (ih _ _).mono (by omega)
    · exact .liftBind q _ h (fun x => ih x _)

noncomputable def recorder (q : PermQuery X) (s : List (Entry X)) :=
  (PMF.uniformOfFintype X).map fun x => (x,(q,x)::s)

theorem iid_logged (p : Program X T) (s : List (Entry X)) :
    iid (logged p s) = (interpret (show (q : PermQuery X) → StateT (List (Entry X)) PMF X from recorder) p).run s := by
  induction p generalizing s with
  | pure => rfl
  | liftBind q k ih =>
    change ((PMF.uniformOfFintype X).bind fun x => iid (logged (k x) ((q,x)::s))) =
      (recorder q s).bind _
    rw [recorder,PMF.bind_map]; exact congrArg (PMF.bind _) (funext fun x => ih x _)

theorem forget_logged (p : Program X T) (c : Cache X) (s : List (Entry X)) (h : fresh p c) :
    (((interpret forgetfulAnswer (logged p s)).run c).map Prod.fst) = iid (logged p s) := by
  induction p generalizing c s with
  | pure => simp [logged,iid,interpret_pure]
  | liftBind q k ih =>
    obtain ⟨miss,tail⟩ := h
    have step : forgetfulAnswer q c = (PMF.uniformOfFintype X).map (fun x => (x,edge q x::c)) := by
      cases q with
      | forward x => exact forgetfulAnswer_forward_of_none miss
      | inverse y => exact forgetfulAnswer_inverse_of_none miss
    change (((forgetfulAnswer q c).bind _).map Prod.fst) = (PMF.uniformOfFintype X).bind _
    rw [step,PMF.bind_map,PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun x => ih x _ _ (tail x))

variable [Fintype Y] [Nonempty Y] [DecidableEq Y]
def bad (f : X → Y) (initial : List Y) (s : List (Entry X)) := ¬ ((s.map (fun e => f e.2)) ++ initial).Nodup

theorem iid_bound (p : Program X T) {n : ℕ} (hn : IsQueryBounded p n) (f : X → Y)
    (hf : (PMF.uniformOfFintype X).map f = PMF.uniformOfFintype Y)
    (initial : List Y) (hi : initial.Nodup) :
    (iid (logged p [])).toOuterMeasure {z | bad f initial z.2} ≤
       (n*initial.length + n.choose 2 : ℕ) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  classical
  rw [iid_logged]
  rw [show initial.length = ([] : List (Entry X)).length + initial.length from (Nat.zero_add _).symm] 
  apply toOuterMeasure_bad_choose_two_le (handler := recorder) (bad := bad f initial) (s := []) (fun s : List (Entry X) => s.length+initial.length)
      ((Fintype.card Y : ℝ≥0∞)⁻¹) _ _ hn
  · simpa [bad] using hi
  · intro q s hs
    let ls := s.map (fun e : Entry X => f e.2) ++ initial
    have hn' : ls.Nodup := Classical.not_not.mp hs
    change (recorder q s).toOuterMeasure _ ≤ _
    rw [recorder,PMF.toOuterMeasure_map_apply]
    have he : ((fun x : X => (x,(q,x)::s)) ⁻¹' {x | bad f initial x.2}) =
        f ⁻¹' {y | y ∈ ls} := by
      ext x
      change ¬ (f x :: ls).Nodup ↔ f x ∈ ls
      simp [hn']
    rw [he,← PMF.toOuterMeasure_map_apply,hf,PMF.toOuterMeasure_uniformOfFintype]
    apply mul_le_mul' _ le_rfl
    have heq : (Finset.univ.filter (fun x => x ∈ ({y | y ∈ ls} : Set Y))) = ls.toFinset := by ext; simp
    rw [heq]; exact_mod_cast (ls.toFinset_card_le.trans (by simp [ls]))
  · intro q s _ x hx _
    change x ∈ (recorder q s).support at hx
    rw [recorder,PMF.mem_support_map_iff] at hx
    obtain ⟨v,_,rfl⟩ := hx
    simp; omega
end Foundations.SpongeSampling
