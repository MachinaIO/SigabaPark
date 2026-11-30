import Definitions.Def_Foundations_RevealInversion

/-! Boneh–Shoup §14.2.1, Theorem 14.2 (p. 587). For fixed adversary
coins the adversary sees the verification key, optionally requests one
signature, then returns a message and its indexed list of proposed preimages.
A signature on m has exactly one component for every member of P(m).
The PRF wrapper instantiates the entire key from its oracle. The inversion
wrapper plants its image at one index, without knowing that preimage. -/
namespace Foundations.GeneralLamport

variable {M X Y : Type} {n : ℕ}
abbrev Table (n : ℕ) (X : Type) := Fin n → X
def Free (P : M → Finset (Fin n)) := ∀ a b, a ≠ b → ¬ P a ⊆ P b
abbrev Forgery (P : M → Finset (Fin n)) (X : Type) := (m : M) × ({i // i ∈ P m} → X)
abbrev Public (n : ℕ) (Y : Type) := Fin n → Y

structure Attacker (P : M → Finset (Fin n)) (X Y : Type) where
  query : Public n Y → Option M
  finish : Public n Y → (Fin n → Option X) → Forgery P X

def revealed (P : M → Finset (Fin n)) (q : Option M) := q.elim ∅ P
def sign (P : M → Finset (Fin n)) (q : Option M) (xs : Table n X) (i : Fin n) :=
  if i ∈ revealed P q then some (xs i) else none
def accepts {P : M → Finset (Fin n)} (f : X → Y) (ys : Public n Y) (σ : Forgery P X) :=
  ∀ i : {i // i ∈ P σ.1}, f (σ.2 i) = ys i

instance {P : M → Finset (Fin n)} [DecidableEq Y] (f : X → Y) (ys : Public n Y) (σ : Forgery P X) :
    Decidable (accepts f ys σ) := inferInstanceAs (Decidable (∀ i : {i // i ∈ P σ.1}, f (σ.2 i) = ys i))

def valid [DecidableEq M] [DecidableEq Y] (P : M → Finset (Fin n)) (f : X → Y)
    (A : Attacker P X Y) (xs : Table n X) : Bool :=
  let ys := f ∘ xs
  let q := A.query ys
  let σ := A.finish ys (sign P q xs)
  decide (q ≠ some σ.1 ∧ accepts f ys σ)

def fresh (P : M → Finset (Fin n)) (q : Option M) (m : M) := P m \ revealed P q

theorem nonempty_of_free [Nontrivial M] (P : M → Finset (Fin n)) (hf : Free P) (m : M) :
    (P m).Nonempty := by
  obtain ⟨b,hb⟩ := exists_ne m
  by_contra! he
  exact hf m b hb.symm (by simp [he])

theorem fresh_nonempty (P : M → Finset (Fin n)) (hf : Free P) (hne : ∀ m, (P m).Nonempty) (q : Option M)
    (m : M) (hq : q ≠ some m) : (fresh P q m).Nonempty := by
  cases q with
  | none => simpa [fresh,revealed] using hne m
  | some b =>
    apply Finset.sdiff_nonempty.mpr
    exact hf m b (by intro h;subst b;exact hq rfl)

/-- Return a canonical fresh index of the proposed signature, if one exists. -/
def extract (P : M → Finset (Fin n)) (q : Option M) (σ : Forgery P X) : Option (Fin n × X) :=
  if h : (fresh P q σ.1).Nonempty then
    let j := (fresh P q σ.1).min' h
    let hj := Finset.mem_sdiff.mp ((fresh P q σ.1).min'_mem h)
    some (j,σ.2 ⟨j,hj.1⟩)
  else none

def index (P : M → Finset (Fin n)) (f : X → Y) (A : Attacker P X Y) (xs : Table n X) :=
  let ys := f ∘ xs
  let q := A.query ys
  (extract P q (A.finish ys (sign P q xs))).map Prod.fst

def invert (P : M → Finset (Fin n)) (f : X → Y) (A : Attacker P X Y)
    (y : Y) (dummy : Table n X) (j : Fin n) : Option X :=
  let ys := Function.update (f ∘ dummy) j y
  let q := A.query ys
  if j ∈ revealed P q then none else
    (extract P q (A.finish ys (sign P q dummy))).bind fun pair =>
      if pair.1 = j then some pair.2 else none

def wins [DecidableEq Y] (f : X → Y) (y : Y) (answer : Option X) :=
  answer.any (fun x => decide (f x = y))

theorem plant [DecidableEq M] [DecidableEq Y] (P : M → Finset (Fin n)) (hf : Free P)
    (hneCode : ∀ m, (P m).Nonempty)
    (f : X → Y) (A : Attacker P X Y) (x : X) (dummy : Table n X) (j : Fin n)
    (hv : valid P f A (Function.update dummy j x) = true)
    (hi : index P f A (Function.update dummy j x) = some j) :
    wins f (f x) (invert P f A (f x) dummy j) = true := by
  let xs := Function.update dummy j x
  let ys := f ∘ xs
  let q := A.query ys
  let σ := A.finish ys (sign P q xs)
  have hpub : Function.update (f ∘ dummy) j (f x) = ys := by
    funext i;by_cases h : i=j <;> simp [ys,xs,h,Function.comp_def,Function.update_apply]
  change decide (q ≠ some σ.1 ∧ accepts f ys σ) = true at hv
  obtain ⟨hq,hv⟩ := of_decide_eq_true hv
  have hn := fresh_nonempty P hf hneCode q σ.1 hq
  let J := (fresh P q σ.1).min' hn
  have hj := Finset.mem_sdiff.mp ((fresh P q σ.1).min'_mem hn)
  have hex : extract P q σ = some (J,σ.2 ⟨J,hj.1⟩) := by simp [extract,hn,J]
  change (extract P q σ).map Prod.fst = some j at hi
  rw [hex] at hi
  have hjj : J = j := Option.some.inj hi
  have hne : j ∉ revealed P q := hjj ▸ hj.2
  have hsig : sign P q dummy = sign P q xs := by
    funext i
    by_cases h : i ∈ revealed P q
    · have hij : i ≠ j := by intro he;exact hne (he ▸ h)
      simp [sign,h,xs,hij]
    · simp [sign,h]
  simp only [invert,hpub,show A.query ys = q from rfl,if_neg hne,hsig,show A.finish ys (sign P q xs) = σ from rfl,hex,Option.bind_some,hjj,ite_true,wins,Option.any_some,decide_eq_true_eq]
  have hz := hv ⟨J,hj.1⟩
  simpa [ys,xs,hjj] using hz

theorem coverage [DecidableEq M] [DecidableEq Y] (P : M → Finset (Fin n)) (hf : Free P)
    (hneCode : ∀ m, (P m).Nonempty)
    (f : X → Y) (A : Attacker P X Y) (xs : Table n X) (hv : valid P f A xs = true) :
    ∃ j, index P f A xs = some j := by
  let ys := f ∘ xs
  let q := A.query ys
  let σ := A.finish ys (sign P q xs)
  change decide (q ≠ some σ.1 ∧ accepts f ys σ) = true at hv
  have hn := fresh_nonempty P hf hneCode q σ.1 (of_decide_eq_true hv).1
  refine ⟨(fresh P q σ.1).min' hn,?_⟩
  change (extract P q σ).map Prod.fst = _
  simp [extract,hn]

end Foundations.GeneralLamport
