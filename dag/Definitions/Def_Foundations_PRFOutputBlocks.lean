import Definitions.Def_Foundations_PRF
import Definitions.Def_Foundations_PRG
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.List.OfFn

/-! # Fixed distinct PRF inputs as generator blocks
Boneh–Shoup v0.6, Theorem 4.8, p. 138. Query the PRF challenger once at
each of a fixed ordered list of distinct input words and concatenate replies.
The fixed schedule works for arbitrary input and block widths, including zero.
-/
namespace Foundations.PRFOutputBlocks
open SigabaNeo Cslib

abbrev Word := List Bool

noncomputable def collect (p : PRF.Params) (g : Word → PMF Word) : List Word → PMF Word
  | [] => PMF.pure []
  | x::xs => ((PRF.evalOracle p.inLen g (0,x) ()).map Prod.fst).bind fun w =>
    (collect p g xs).map (w ++ ·)

def points {n t : ℕ} (e : Fin t ↪ (Fin n → Bool)) : List Word :=
  List.ofFn fun i => PRF.funWord (e i)

def flattenEquiv (t m : ℕ) : (Fin t → Fin m → Bool) ≃ (Fin (t*m) → Bool) :=
  (Equiv.curry (Fin t) (Fin m) Bool).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

theorem flatten_eq (t m : ℕ) (g : Fin t → Fin m → Bool) :
    PRF.funWord (flattenEquiv t m g) = (List.ofFn fun i => PRF.funWord (g i)).flatten := by
  change List.ofFn _ = _
  rw [List.ofFn_mul]
  congr 1
  congr 1
  funext i
  change List.ofFn _ = List.ofFn _
  congr 1
  funext j
  have hj : (⟨i.val*m+j.val,by
    have hm := Nat.mul_le_mul_right m i.isLt
    rw [Nat.succ_mul] at hm
    have := j.isLt
    omega⟩ : Fin (t*m)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  rw [hj]
  change g (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = g i j
  rw [Equiv.symm_apply_apply]

theorem fixed_collect (p : PRF.Params) (f : PRF.Funs p.inLen p.outLen) (xs : List Word)
    (hx : ∀ x ∈ xs, x.length = p.inLen) :
    collect p (PRF.applyFun f) xs =
      PMF.pure ((xs.map fun x => PRF.funWord (f (PRF.wordFun p.inLen x))).flatten) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [collect,PRF.evalOracle,PRF.applyFun,hx x (.head ..),
      ih (fun v hv => hx v (.tail _ hv)),PMF.pure_map,PMF.pure_bind]

theorem ideal_uniform (p : PRF.Params) (t : ℕ) (e : Fin t ↪ (Fin p.inLen → Bool)) :
    (PRF.idealFun p).bind (fun g => collect p g (points e)) = uniformWord (t*p.outLen) := by
  rw [PRF.idealFun,PMF.bind_map]
  let U := Probability.PMF.uniformOfFintype (PRF.Funs p.inLen p.outLen)
  let restriction := fun (f : PRF.Funs p.inLen p.outLen) (i : Fin t) => f (e i)
  have hr : U.map restriction = Probability.PMF.uniformOfFintype (Fin t → Fin p.outLen → Bool) :=
    Probability.PMF.uniformOfFintype_pi_map_comp_embedding e
  have hflat := Probability.PMF.uniformOfFintype_map_equiv (flattenEquiv t p.outLen)
  calc
    _ = ((U.map restriction).map (flattenEquiv t p.outLen)).map PRF.funWord := by
      rw [PMF.map_comp,PMF.map_comp,← PMF.bind_pure_comp]
      apply Probability.PMF.bind_congr_on_support
      intro f _
      dsimp only [Function.comp_apply]
      rw [fixed_collect p f _ (by
        intro x hx
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
        exact PRF.funWord_length _),flatten_eq]
      simp [points,List.map_ofFn,restriction,Function.comp_def,PRF.wordFun_funWord]
    _ = _ := by rw [hr,hflat];rfl

end Foundations.PRFOutputBlocks
