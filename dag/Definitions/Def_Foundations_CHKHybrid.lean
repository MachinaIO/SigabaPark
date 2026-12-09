import Definitions.Def_Foundations_CHKBound

/-! # Embedding a selective IBE challenge at a chosen encryption query
Other encryption queries are answered locally with independently supplied
one-time keys. All issued challenge ciphertexts are excluded from decryption. -/
namespace Foundations.CHKTranscript
open Cslib
variable {I C S M K : Type} [DecidableEq I] [DecidableEq C] [DecidableEq S]

inductive Multi (I C S M : Type) where
  | stop (b : Bool)
  | openCt (e : Env I C S) (next : Option M → Multi I C S M)
  | encrypt (ms : M × M) (next : Env I C S → Multi I C S M)

structure Setup (I C S M K : Type) where
  keys : ℕ → I
  enc : ℕ → I → M → C
  sign : ℕ → C → S
  verify : I → C → S → Bool
  extract : I → K
  dec : K → C → Option M

variable (t : Setup I C S M K)
def issue (n : ℕ) := challenge (t.keys n) (t.enc n) (t.sign n)
def decrypt (e : Env I C S) :=
  if t.verify e.1 e.2.1 e.2.2 then t.dec (t.extract e.1) e.2.1 else none

def hybrid : Multi I C S M → ℕ → ℕ → List (Env I C S) → Bool
  | .stop b,_,_,_ => b
  | .openCt e f,n,left,ban => hybrid (f (if e ∈ ban then none else decrypt t e)) n left ban
  | .encrypt ms f,n,left,ban =>
    let e := issue t n (decide (0<left)) ms
    hybrid (f e) (n+1) (left-1) (e::ban)

def after : Multi I C S M → ℕ → List (Env I C S) → Script I C S M Bool
  | .stop b,_,_ => .pure b
  | .openCt e f,n,ban => if e ∈ ban then after (f none) n ban
      else .liftBind e (fun m => after (f m) n ban)
  | .encrypt ms f,n,ban =>
    let e := issue t n false ms
    after (f e) (n+1) (e::ban)

def pre (dummy : M) : Multi I C S M → ℕ → ℕ → List (Env I C S) → Script I C S M (Choose I C S M)
  | .stop b,_,_,_ => .pure ((dummy,dummy),fun _ => .pure b)
  | .openCt e f,n,j,ban => if e ∈ ban then pre dummy (f none) n j ban
      else .liftBind e (fun m => pre dummy (f m) n j ban)
  | .encrypt ms f,n,0,ban => .pure (ms,fun e => after t (f e) (n+1) ban)
  | .encrypt ms f,n,j+1,ban =>
    let e := issue t n true ms
    pre dummy (f e) (n+1) j (e::ban)

theorem real_none (vk : I) (e : Env I C S) :
    realDec vk t.verify t.extract t.dec none e = decrypt t e := by
  cases hv : t.verify e.1 e.2.1 e.2.2 <;> simp [realDec,decrypt,hv]

theorem real_signed (ct e : Env I C S) :
    realDec ct.1 t.verify t.extract t.dec (some ct.2) e =
      if e=ct then none else decrypt t e := by
  have h : e = ct ↔ e.1 = ct.1 ∧ e.2 = ct.2 := Prod.ext_iff
  cases hv : t.verify e.1 e.2.1 e.2.2 <;> by_cases he : e=ct <;> simp_all [realDec,decrypt]

theorem ban_congr (p : Multi I C S M) (n left : ℕ) (a b : List (Env I C S))
    (h : ∀ e, e ∈ a ↔ e ∈ b) : hybrid t p n left a = hybrid t p n left b := by
  induction p generalizing n left a b with
  | stop => rfl
  | openCt e f ih => simp only [hybrid,h]; apply ih; exact h
  | encrypt ms f ih =>
    simp only [hybrid]; apply ih
    intro e; simp only [List.mem_cons,h]

theorem after_law (p : Multi I C S M) (n : ℕ) (ban : List (Env I C S)) (ct : Env I C S) :
    run (realDec ct.1 t.verify t.extract t.dec (some ct.2)) (after t p n ban) =
      hybrid t p n 0 (ct::ban) := by
  induction p generalizing n ban with
  | stop => rfl
  | openCt e f ih =>
    simp only [after,hybrid,List.mem_cons]
    by_cases hb : e∈ban
    · simp [hb,ih]
    · simp only [hb,ite_false,or_false,run,real_signed]
      split <;> apply ih
  | encrypt ms f ih =>
    simp only [after,hybrid,lt_self_iff_false,decide_false,Nat.zero_sub]
    rw [ih]
    apply ban_congr
    intro e; simp only [List.mem_cons]; tauto

end Foundations.CHKTranscript
