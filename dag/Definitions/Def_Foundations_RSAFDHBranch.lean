import Definitions.Def_Foundations_RevealInversion

/-! # The hidden signing bit in randomized RSA-FDH

Boneh–Shoup, Theorem 13.7, pp. 544–546. In the random-function hybrid fix the
two roots for each message and give their public images to the adversary.
Its adaptive signing query receives just the root selected by the secret signing
bit. A successful forgery has never requested its own message. Flipping the bit
at that message preserves the transcript and switches whether the forgery uses
the challenge branch. Fixing roots and adversary coins is legitimate here because
the theorem holds for every table and every strategy. -/
namespace Foundations.RSAFDHBranch
open RevealInversion
variable {I X Y : Type} [DecidableEq I] [DecidableEq Y]

def signed (roots : I → Bool → X) (bits : I → Bool) (i : I) := (bits i, roots i (bits i))

def flip (j : I) : (I → Bool) ≃ (I → Bool) where
  toFun b := Function.update b j (!(b j))
  invFun b := Function.update b j (!(b j))
  left_inv b := by funext i; by_cases e : i=j <;> simp [Function.update_apply,e]
  right_inv b := by funext i; by_cases e : i=j <;> simp [Function.update_apply,e]

/-- For target j, compute the branch of an accepted fresh forgery, if any. -/
def branch (f : X → Y) (A : Strategy I (Bool × X) (Bool → Y)) (roots : I → Bool → X)
    (t : ℕ) (bits : I → Bool) (j : I) : Option Bool := do
  let ((i,b,x),log) ← run A (fun k c => f (roots k c)) (fun k => some (signed roots bits k)) t []
  if i=j ∧ j ∉ log.map Prod.fst ∧ f x = f (roots i b) then some b else none

theorem maskedBranch (f : X → Y) (A : Strategy I (Bool × X) (Bool → Y)) (roots : I → Bool → X)
    (t : ℕ) (bits : I → Bool) (j : I) :
    branch f A roots t bits j =
    (run A (fun k c => f (roots k c)) (masked j (signed roots bits)) t []).bind
      (fun r => if r.1.1 = j ∧ f r.1.2.2 = f (roots r.1.1 r.1.2.1) then some r.1.2.1 else none) := by
  rw [mask_run _ _ _ _ _ _ (by simp)]
  unfold branch
  cases hr : run A _ _ t [] with
  | none => rfl
  | some r =>
    rcases r with ⟨⟨i,b,x⟩,log⟩
    by_cases e : i=j <;> by_cases seen : j ∈ log.map Prod.fst <;> simp [Option.filter,e,seen]

theorem flipBranch (f : X → Y) (A : Strategy I (Bool × X) (Bool → Y)) (roots : I → Bool → X)
    (t : ℕ) (bits : I → Bool) (j : I) :
    branch f A roots t (flip j bits) j = branch f A roots t bits j := by
  have eq : masked j (signed roots (flip j bits)) = masked j (signed roots bits) := by
    funext k
    by_cases e : k=j <;> simp [masked,signed,flip,e,Function.update_apply]
  rw [maskedBranch,eq,← maskedBranch]

end Foundations.RSAFDHBranch
