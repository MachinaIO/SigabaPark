import Definitions.Def_Foundations_SpongePermutation

/-! # Completing a sponge collision finder's transcript with the two absorption paths -/
namespace Foundations.SpongeSampling
open Cslib Cslib.Probability Cslib.RandomPermutation Cslib.OracleComp Cslib.Crypto Cslib.Crypto.Sponge
variable {X T U : Type} [DecidableEq X]

def asks (π : Equiv.Perm X) : Program X T → List (Entry X)
  | .pure _ => []
  | .liftBind q k => (q,evalPerm π q)::asks π (k (evalPerm π q))

theorem recorded (π : Equiv.Perm X) (p : Program X T) (s : List (Entry X)) :
    (det π (logged p s)).2 = (asks π p).reverse ++ s := by
  induction p generalizing s with
  | pure => rfl
  | liftBind q k ih =>
    change (det π (logged (k _) ((q,evalPerm π q)::s))).2 = _
    rw [ih]; simp [asks,List.reverse_cons]

theorem asks_correct (π : Equiv.Perm X) (p : Program X T) {q x} (hx : (q,x) ∈ asks π p) :
    evalPerm π q = x := by
  induction p with
  | pure => cases hx
  | liftBind u k ih =>
    rcases List.mem_cons.mp hx with he|he
    · cases he; rfl
    · exact ih _ he

def pairOf (e : Entry X) := edge e.1 e.2
theorem preserves (π : Equiv.Perm X) (p : Program X T) (c : Cache X) (hc : AgreesWith c π) :
    ∀ e ∈ asks π p, pairOf e ∈ (asks π (clean p c)).map pairOf ++ c := by
  induction p generalizing c with
  | pure => simp [asks]
  | liftBind q k ih =>
    cases h : cachedAnswer c q with
    | some x =>
      have he : evalPerm π q = x := by
        cases q with
        | forward => exact hc.apply_of_lookup_eq_some h
        | inverse => exact hc.symm_apply_of_invLookup_eq_some h
      have mem : edge q x ∈ c := by
        cases q with
        | forward => exact mem_of_lookup_eq_some h
        | inverse => exact mem_of_invLookup_eq_some h
      simp only [clean,h,asks,he,List.mem_cons]
      rintro e (rfl|hm)
      · exact List.mem_append_right _ mem
      · exact ih _ c hc e hm
    | none =>
      let z := evalPerm π q
      have hc' : AgreesWith (edge q z::c) π := by
        cases q <;> simp [edge,z,evalPerm,PermQuery.toCacheEntry,agreesWith_cons,hc]
      simp only [clean,h,asks,List.map_cons,List.cons_append,List.mem_cons]
      rintro e (rfl|hm)
      · exact Or.inl rfl
      · have hh := ih z (edge q z::c) hc' e hm
        simp only [List.mem_append,List.mem_cons] at hh ⊢
        tauto

theorem asks_bind (π : Equiv.Perm X) (p : Program X T) (f : T → Program X U) :
    asks π (p >>= f) = asks π p ++ asks π (f (det π p)) := by
  induction p with
  | pure => rfl
  | liftBind q k ih => exact congrArg (List.cons _) (ih _)

theorem det_bind (π : Equiv.Perm X) (p : Program X T) (f : T → Program X U) :
    det π (p >>= f) = det π (f (det π p)) := by
  induction p with
  | pure => rfl
  | liftBind q k ih => exact ih _

abbrev State (r c : ℕ) := BitString r × BitString c
abbrev Messages := List Bool × List Bool
def follow {r c : ℕ} : List (BitString r) → State r c → Program (State r c) Unit
  | [],_ => .pure ()
  | m::ms,s => .liftBind (.forward (s.1+m,s.2)) (follow ms)

theorem follow_mem {r c : ℕ} (π : Equiv.Perm (State r c)) (a : List (BitString r)) (m b) (s : State r c) :
    let t := a.foldl (absorbStep π) s
    let x := (t.1 + m,t.2)
    (PermQuery.forward x,π x) ∈ asks π (follow (a ++ m::b) s) := by
  induction a generalizing s with
  | nil => exact .head _
  | cons v a ih => exact .tail _ (ih (π (s.1+v,s.2)))

def blocks (r : ℕ) (s : List Bool) := toBlocks r (pad r s)
def check {r c : ℕ} (p : Program (State r c) Messages) : Program (State r c) Messages := do
  let z ← p
  let _ ← follow (blocks r z.1) 0
  let _ ← follow (blocks r z.2) 0
  return z

theorem checked {r c : ℕ} (π : Equiv.Perm (State r c)) (p : Program (State r c) Messages) :
    let z := det π p
    let log := (det π (logged (clean (check p) []) [])).2
    ∀ x, (IsInput π (blocks r z.1) x ∨ IsInput π (blocks r z.2) x) →
      (.forward x,π x) ∈ log ∨ (.inverse (π x),x) ∈ log := by
  intro z log x hx
  have visit (ms : List (BitString r)) (h : IsInput π ms x) :
      (.forward x,π x) ∈ asks π (follow ms 0) := by
    obtain ⟨a,m,b,rfl,rfl⟩ := h
    exact follow_mem π a m b 0
  have inAll : (.forward x,π x) ∈ asks π (check p) := by
    simp only [check,asks_bind,asks,List.append_nil,List.mem_append]
    exact Or.inr (hx.imp (visit _) (fun h => Or.inl (visit _ h)))
  have he := preserves π (check p) [] (agreesWith_nil π) _ inAll
  simp only [List.append_nil,List.mem_map] at he
  obtain ⟨⟨q,v⟩,hv,hpair⟩ := he
  have hh := asks_correct π _ hv
  have mem : (q,v) ∈ log := by simpa [log,recorded] using hv
  cases q with
  | forward y =>
    change (y,v) = (x,π x) at hpair
    cases hpair; exact Or.inl mem
  | inverse y =>
    change (v,y) = (x,π x) at hpair
    cases hpair; exact Or.inr mem
end Foundations.SpongeSampling
