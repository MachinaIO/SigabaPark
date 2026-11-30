import Definitions.Def_Foundations_MaskedChainCollision
import CslibFrontier.Probability.PMF.Uniform

/-! # Programming a masked iteration at a prescribed block
Each prefix is split at its unique highest mask index. The permutation writes
the masked input at that split into its key coordinate, then continues on the
suffix. Only lower coordinates occur on either side of a split. -/
namespace Foundations.MaskedChainPlant
variable {I D M : Type} [DecidableEq I] [AddCommGroup D]
abbrev Key (I D : Type) := I → D
abbrev Word (I M : Type) := List (I × M)

def fold (h : D × M → D) (k : Key I D) : D → Word I M → D
  | x,[] => x
  | x,(i,m)::w => fold h k (h (k i+x,m)) w

def lastRaw (h : D × M → D) (k : Key I D) (x : D) (pre : Word I M) (last : I) :=
  k last + fold h k x pre

theorem fold_append (h : D × M → D) (k : Key I D) (x : D) (u v : Word I M) :
    fold h k x (u++v) = fold h k (fold h k x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih _

def avoids (i : I) (w : Word I M) := ∀ a ∈ w, a.1 ≠ i
def free (i : I) (init : Key I D → D) := ∀ k z, init (Function.update k i z) = init k

theorem fold_free (h : D × M → D) (i : I) (start : Key I D → D) (ht : free i start)
    (w : Word I M) (hw : avoids i w) : free i (fun k => fold h k (start k) w) := by
  induction w generalizing start with
  | nil => exact ht
  | cons a w ih =>
    apply ih (fun k => h (k a.1 + start k,a.2))
    · intro k z
      dsimp only
      rw [Function.update_of_ne (hw _ (.head _)),ht]
    · exact fun b hb => hw _ (.tail _ hb)

def shift (i : I) (f : Key I D → D) (hf : free i f) : Equiv.Perm (Key I D) where
  toFun k := Function.update k i (k i+f k)
  invFun k := Function.update k i (k i-f k)
  left_inv k := by simp [hf _ _,Function.update_idem]
  right_inv k := by simp [hf _ _,Function.update_idem]

/-- A decomposition ends at the target block. Each split uses a mask that
does not occur elsewhere in the prefix or the remaining suffix. -/
inductive Plan (I M : Type) where
  | last (w : Word I M) (i : I) (m : M)
  | step (w : Word I M) (i : I) (m : M) (next : Plan I M)

def Plan.pre : Plan I M → Word I M
  | .last w _ _ => w
  | .step w i m p => w ++ (i,m)::p.pre
def Plan.point : Plan I M → I × M
  | .last _ i m => (i,m)
  | .step _ _ _ p => p.point
def Plan.valid : Plan I M → Prop
  | .last w i _ => avoids i w
  | .step w i _ p => avoids i w ∧ avoids i p.pre ∧ p.point.1 ≠ i ∧ p.valid

def Plan.perm (h : D × M → D) (p : Plan I M) (hp : p.valid) (start : Key I D → D)
    (hs : ∀ a ∈ p.pre ++ [p.point], free a.1 start) : Equiv.Perm (Key I D) :=
  match p with
  | .last w i m => shift i (fun k => fold h k (start k) w)
      (fold_free h i start (hs (i,m) (by simp [Plan.pre,Plan.point])) w hp)
  | .step w i m p =>
    let e := shift i (fun k => fold h k (start k) w)
      (fold_free h i start (hs (i,m) (by simp [Plan.pre])) w hp.1)
    e.trans (p.perm h hp.2.2.2 (fun k => h (k i,m)) (by
      intro a ha k z
      have ne : i ≠ a.1 := by
        rcases List.mem_append.mp ha with ha|ha
        · exact (hp.2.1 a ha).symm
        · obtain rfl : a = p.point := by simpa using ha
          exact hp.2.2.1.symm
      dsimp only
      rw [Function.update_of_ne ne]))

theorem Plan.law (h : D × M → D) (p : Plan I M) (hp : p.valid) (start : Key I D → D)
    (hs : ∀ a ∈ p.pre ++ [p.point], free a.1 start) (k : Key I D) :
    p.perm h hp start hs k p.point.1 = lastRaw h k (start k) p.pre p.point.1 := by
  induction p generalizing start k with
  | last w i m => simp [perm,shift,lastRaw,pre,point]
  | step w i m p ih =>
    let f := fun (k : Key I D) => fold h k (start k) w
    let k' := Function.update k i (k i+f k)
    change (p.perm h _ (fun v => h (v i,m)) _ k') p.point.1 = _
    refine (ih hp.2.2.2 (fun v => h (v i,m)) _ k').trans ?_
    have he : k' p.point.1 = k p.point.1 := Function.update_of_ne hp.2.2.1 _ _
    have hi : k' i = k i+f k := Function.update_self ..
    have hfold := fold_free h i (fun _ : Key I D => h (k i+f k,m))
      (fun _ _ => rfl) p.pre hp.2.1 k (k i+f k)
    simp only [lastRaw,pre,point,fold_append,fold,he,hi]
    exact congrArg (k p.point.1 + ·) hfold

end Foundations.MaskedChainPlant
