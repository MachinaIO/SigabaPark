import Definitions.Def_Foundations_XorTarget_Machines

/-! # Equality of the TCR and second-preimage success experiments
The target phase may randomize both its target and its continuation. The
continuation receives the fresh key after the target has been fixed.
-/
namespace Foundations.XorTarget
open SigabaNeo Cslib OTP
open scoped ENNReal

noncomputable def targetGame {T : Type} [DecidableEq T] (n : ℕ) (H : Word → T)
    (m : Word) (A : Machine) : PMF Bool :=
  (uniformWord n).bind fun k => (A.run k).map fun y =>
    decide (y.length = n ∧ y ≠ m ∧ H (xorWord y k) = H (xorWord m k))

noncomputable def preimageGame {T : Type} [DecidableEq T] (n : ℕ) (H : Word → T)
    (B : Machine) : PMF Bool :=
  (uniformWord n).bind fun x => (B.run x).map fun z =>
    decide (z.length = n ∧ z ≠ x ∧ H z = H x)

theorem reduction {T : Type} [DecidableEq T] (n b : ℕ) (H : Word → T) (m : Word)
    (A : Machine) (hm : m.length = n) (hn : n ≤ b) (ha : A.time ≤ b) :
    targetGame n H m A = preimageGame n H (finder b m A) := by
  have shift : (uniformWord n).map (fun k => xorWord k m) = uniformWord n :=
    BitString.uniformList_map_of_bijective _ (xorWord_right_bijective m) (fun _ => length_xorWord _ _) n
  unfold preimageGame
  rw [← shift,PMF.bind_map]
  apply Schnorr.bind_congr_on_support
  intro k hk
  have hkn : k.length = n := BitString.length_of_mem_support_uniformList hk
  simp only [Function.comp_apply]
  rw [finder_run _ _ _ _ (hm.le.trans hn) (by simp [hkn,hn]) ha,
    xorWord_xorWord_right,PMF.map_comp]
  apply congrArg (fun f => (A.run k).map f)
  funext y
  have inj := (xorWord_right_bijective k).1
  have e : (xorWord y k ≠ xorWord m k) ↔ y ≠ m := not_congr inj.eq_iff
  simp only [Function.comp_apply,length_xorWord,xorWord_comm k m (hkn.trans hm.symm),e]

end Foundations.XorTarget
