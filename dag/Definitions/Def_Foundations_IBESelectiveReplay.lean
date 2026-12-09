import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
/-! # Selective replay of adaptive identity queries
Slots index first evaluations of external identities. The challenger records
the digest of each legal key query and the slot of its legal challenge.
Fix coins for the IBE algorithms and the client. The selective wrapper
commits to the guessed slot's digest before the first client action. It then
rejects forbidden key requests and forwards only the guessed challenge.
The slot of an internal key-only lookup can be included in the guess space. -/
namespace Foundations.IBESelectiveReplay
variable {I D A : Type} [DecidableEq I] [DecidableEq D] {n : ℕ}
inductive Request (I : Type)
  | hash (id : I)
  | key (id : I)
  | challenge (id : I) (m₀ m₁ : List Bool)
def Request.name : Request I → I
  | .hash i | .key i | .challenge i _ _ => i
inductive Client (I A : Type)
  | done (value : A)
  | ask (request : Request I) (next : List Bool → Client I A)
structure State (I : Type) where
  names : List I := []
  keys : List ℕ := []
  target : Option ℕ := none
  steps : ℕ := 0
structure Base (D : Type) where
  digest : D → List Bool
  key : ℕ → D → List Bool
  challenge : ℕ → D → List Bool → List Bool → List Bool
inductive Action (n : ℕ)
  | silent
  | key (j : Fin n)
  | challenge (j : Fin n)
def allowed (tape : Fin n → D) (guess : Fin n) : Action n → Bool
  | .silent => true
  | .key j => decide (tape j ≠ tape guess)
  | .challenge j => decide (j=guess)
def step (base : Base D) (tape : Fin n → D) (s : State I) (r : Request I) :
    Option ((Unit → List Bool) × State I × Action n) :=
  let i := r.name
  let j := s.names.idxOf i
  if hj : j<n then
    let slot : Fin n := ⟨j,hj⟩
    let d := tape slot
    let s' := {s with names := if i ∈ s.names then s.names else s.names ++ [i], steps := s.steps+1}
    match r with
    | .hash _ => some (fun _ => base.digest d,s',.silent)
    | .key _ =>
      if s.target=some j then some (fun _ => [],s',.silent)
      else some (fun _ => base.key s.steps d,{s' with keys := j::s.keys},.key slot)
    | .challenge _ x y =>
      if s.target.isSome || decide (j ∈ s.keys) || decide (x.length ≠ y.length) then some (fun _ => [],s',.silent)
      else some (fun _ => base.challenge s.steps d x y,{s' with target := some j},.challenge slot)
  else none
def real (base : Base D) (tape : Fin n → D) : Client I A → State I → Option (A × List (Action n))
  | .done a, _ => some (a,[])
  | .ask r next, s => do
    let (w,s',op) ← step base tape s r
    let (a,ops) ← real base tape (next (w ())) s'
    return (a,op::ops)
def selective (base : Base D) (tape : Fin n → D) (guess : Fin n) : Client I A → State I → Option A
  | .done a, _ => some a
  | .ask r next, s => do
    let (w,s',op) ← step base tape s r
    if allowed tape guess op then selective base tape guess (next (w ())) s' else none
theorem coupling (base : Base D) (tape : Fin n → D) (guess : Fin n) (client : Client I A) (s : State I) :
    selective base tape guess client s =
      (real base tape client s).bind (fun (a,ops) => if ops.all (allowed tape guess) then some a else none) := by
  induction client generalizing s with
  | done a => rfl
  | ask r next ih =>
    cases e : step base tape s r with
    | none => simp [real,selective,e]
    | some z =>
      obtain ⟨w,s',op⟩ := z
      cases h : allowed tape guess op <;> cases f : real base tape (next (w ())) s' with
      | none => simp [real,selective,e,h,ih,f]
      | some v => rcases v with ⟨a,ops⟩; simp [real,selective,e,h,ih,f]
def admissible (selected : Fin n) : Action n → Prop
  | .silent => True
  | .key j => j≠selected
  | .challenge j => j=selected
theorem unique_guess (tape : Fin n → D) (hinj : Function.Injective tape) (selected guess : Fin n)
    (ops : List (Action n)) (ch : Action.challenge selected ∈ ops) (legal : ∀ op ∈ ops, admissible selected op) :
    ops.all (allowed tape guess)=true ↔ guess=selected := by
  rw [List.all_eq_true]
  constructor
  · intro h
    simpa [allowed,eq_comm] using h _ ch
  · rintro rfl op ho
    specialize legal op ho
    cases op <;> simp_all [allowed,admissible,hinj.eq_iff]
end Foundations.IBESelectiveReplay
