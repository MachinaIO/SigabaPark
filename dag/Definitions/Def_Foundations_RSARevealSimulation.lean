import Definitions.Def_Foundations_RSARevealMask
import Definitions.Def_Foundations_RevealInversion

/-! # Adaptive unit-group RSA inversion with multiple planted slots

For a fixed independent mark table, the simulated public images match a real
repeated-RSA instance. On every successful transcript that avoids marked
reveal positions and outputs at a marked position, the simulator returns a
root of the original challenge. Replacing the preimage table by its marked
blinding is a permutation for every fixed challenge root and mark pattern. -/
namespace Foundations.RSARevealMask
open RevealInversion
variable {I G : Type} [DecidableEq I] [CommGroup G] [DecidableEq G]

def blind (mark : I → Bool) (root : G) : (I → G) ≃ (I → G) where
  toFun z i := if mark i then z i * root else z i
  invFun x i := if mark i then x i / root else x i
  left_inv z := by funext i; cases h : mark i <;> simp [h]
  right_inv z := by funext i; cases h : mark i <;> simp [h]

def images (e : ℕ) (y : G) (z : I → G) (mark : I → Bool) (i : I) :=
  if mark i then (z i)^e*y else (z i)^e

def invert (e : ℕ) (A : Strategy I G G) (t : ℕ) (y : G) (z : I → G) (mark : I → Bool) :
    Option G := do
  let ((i,x),_) ← run A (images e y z mark) (fun j => if mark j then none else some (z j)) t []
  if mark i then some (x/z i) else none

private theorem answers (A : Strategy I G G) (ys : I → G) (orig : I → G)
    (O : I → Option G) : ∀ t l r,
    run A ys (fun j => some (orig j)) t l = some r →
    (∀ j ∈ r.2.map Prod.fst, O j = some (orig j)) →
    l.map Prod.fst ⊆ r.2.map Prod.fst ∧ run A ys O t l = some r
  | 0, _, _, hr, _ => by cases hr
  | t+1,l,r,hr,hO => by
    cases hq : A ys l with
    | inr o => simp [run,hq] at hr; subst r; simp [run,hq]
    | inl j =>
      obtain ⟨hsub,hh⟩ := answers A ys orig O t ((j,orig j)::l) r (by simpa [run,hq] using hr) hO
      have hresp := hO j (hsub (by simp))
      exact ⟨fun i hi => hsub (by simp [hi]),by simpa [run,hq,hresp] using hh⟩

theorem successful (e : ℕ) (A : Strategy I G G) (t : ℕ) (root : G) (z : I → G) (mark : I → Bool)
    (i : I) (x : G) (log : Transcript I G)
    (hr : run A (fun j => ((blind mark root z) j)^e)
        (fun j => some ((blind mark root z) j)) t [] = some ((i,x),log))
    (hlog : ∀ j ∈ log.map Prod.fst, mark j = false) (hm : mark i = true)
    (hx : x^e = ((blind mark root z) i)^e) :
    ∃ v, invert e A t (root^e) z mark = some v ∧ v^e = root^e := by
  have hi : images e (root^e) z mark = fun j => ((blind mark root z) j)^e := by
    funext j; cases hh : mark j <;> simp [images,blind,hh,mul_pow]
  have hh := (answers A _ _ (fun j => if mark j then none else some (z j)) _ _ _ hr
    (fun j hj => by simp [blind,hlog j hj])).2
  refine ⟨x/z i,by simp [invert,hi,hh,hm],?_⟩
  exact unblind e (root^e) (z i) x (by simpa [blind,hm,mul_pow] using hx)

end Foundations.RSARevealMask
