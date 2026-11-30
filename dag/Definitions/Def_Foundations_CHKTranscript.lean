import Definitions.Def_Foundations_DigestMAC

/-! # Selective IBE and strong one-time signature reductions for the CHK transform
The selective identity is fixed before the adaptive interaction. Both stages
can query decryption. The signed challenge itself is excluded in the second
stage, while a second valid signature on the same ciphertext is a forgery.
-/
namespace Foundations.CHKTranscript
open Cslib
variable {I C S M K : Type} [DecidableEq I] [DecidableEq C] [DecidableEq S]
abbrev Env (I C S : Type) := I × C × S
abbrev Script (I C S M X : Type) := OracleComp (fun _ : Env I C S => Option M) X

def run {X : Type} (f : Env I C S → Option M) : Script I C S M X → X
  | .pure x => x
  | .liftBind e k => run f (k (f e))

def scan {X : Type} (f : Env I C S → Option M) (bad : Env I C S → Bool) :
    Script I C S M X → Option (Env I C S)
  | .pure _ => none
  | .liftBind e k => if bad e then some e else scan f bad (k (f e))

theorem diverge {X : Type} (f g : Env I C S → Option M) (bad : Env I C S → Bool)
    (h : ∀ e, f e ≠ g e → bad e = true) (p : Script I C S M X)
    (hne : run f p ≠ run g p) : ∃ e, scan g bad p = some e ∧ bad e = true := by
  induction p with
  | pure x => exact False.elim (hne rfl)
  | liftBind e k ih =>
    by_cases hb : bad e = true
    · exact ⟨e,by simp [scan,hb],hb⟩
    · have he : f e = g e := by by_contra hn; exact hb (h e hn)
      simp only [run,he] at hne
      simpa [scan,hb] using ih (g e) hne

variable (vk : I) (verify : I → C → S → Bool) (extract : I → K) (dec : K → C → Option M)
def validNew (signed : Option (C × S)) (e : Env I C S) : Bool :=
  decide (e.1 = vk) && verify e.1 e.2.1 e.2.2 && decide (some e.2 ≠ signed)

def realDec (signed : Option (C × S)) (e : Env I C S) : Option M :=
  if (e.1 = vk ∧ some e.2 = signed) ∨ verify e.1 e.2.1 e.2.2 = false then none
  else dec (extract e.1) e.2.1

/-- The type of the extraction oracle excludes the selective challenge identity. -/
def simDec (get : (i : I) → i ≠ vk → K) (e : Env I C S) : Option M :=
  if he : e.1 = vk then none else if verify e.1 e.2.1 e.2.2 then dec (get e.1 he) e.2.1 else none

theorem bad_of_diff (signed : Option (C × S)) (e : Env I C S) :
    realDec vk verify extract dec signed e ≠ simDec vk verify dec (fun i _ => extract i) e →
    validNew vk verify signed e = true := by
  by_cases hi : e.1 = vk <;> cases hv : verify e.1 e.2.1 e.2.2 <;>
    by_cases hp : some e.2 = signed <;> simp_all [realDec,simDec,validNew]

abbrev After (I C S M : Type) := Env I C S → Script I C S M Bool
abbrev Choose (I C S M : Type) := (M × M) × After I C S M

def challenge (enc : I → M → C) (sign : C → S) (b : Bool) (ms : M × M) : Env I C S :=
  let c := enc vk (if b then ms.2 else ms.1)
  (vk,c,sign c)

variable (enc : I → M → C) (sign : C → S) (b : Bool) (A : Script I C S M (Choose I C S M))
def play (f : Option (C × S) → Env I C S → Option M) :=
  let pre := run (f none) A
  let ct := challenge vk enc sign b pre.1
  run (f (some ct.2)) (pre.2 ct)

def witness :=
  let sim := simDec vk verify dec (fun i _ => extract i)
  let pre := run sim A
  let ct := challenge vk enc sign b pre.1
  match scan sim (validNew vk verify none) A with
  | some e => some (none,e)
  | none => (scan sim (validNew vk verify (some ct.2)) (pre.2 ct)).map (some ct.2,·)

theorem scan_valid {X : Type} (f : Env I C S → Option M) (bad : Env I C S → Bool)
    (p : Script I C S M X) (e : Env I C S) (he : scan f bad p = some e) : bad e = true := by
  induction p with
  | pure => cases he
  | liftBind u k ih =>
    simp only [scan] at he
    split at he
    · cases he; assumption
    · exact ih _ he

theorem reduction :
    let real := realDec vk verify extract dec
    let sim := simDec vk verify dec (fun i _ => extract i)
    play vk enc sign b A real ≠ play vk enc sign b A (fun _ => sim) →
    ∃ signed e, witness vk verify extract dec enc sign b A = some (signed,e) ∧ validNew vk verify signed e = true := by
  intro real sim hn
  unfold witness
  dsimp only
  simp only [← (show sim = simDec vk verify dec (fun i _ => extract i) from rfl)]
  cases hw : scan sim (validNew vk verify none) A with
  | some e => exact ⟨none,e,rfl,scan_valid _ _ _ _ hw⟩
  | none =>
    have hp : run (real none) A = run sim A := by
      by_contra hd
      obtain ⟨e,he,_⟩ := diverge _ _ _ (bad_of_diff vk verify extract dec none) A hd
      rw [hw] at he; cases he
    simp only [play,hp] at hn
    obtain ⟨e,he,hb⟩ := diverge _ _ _ (bad_of_diff vk verify extract dec _) _ hn
    exact ⟨_,e,by simpa using he,hb⟩
end Foundations.CHKTranscript
