import Definitions.Def_Foundations_RandomizedDigestSign
import Mathlib.Tactic

/-! # Guessing the target of an adaptive randomized-digest forgery

Boneh–Shoup Theorem 13.2. Signing requests depend on previous responses;
a skipped round samples no response. The target adversary commits to the
message in its selected round before it receives that round's salt. A tape
of auxiliary samples provides all other signing salts. -/
namespace Foundations.TargetDigestGame
open SigabaNeo Cslib RandomizedDigestSign
abbrev Row := W × W × W
abbrev Log := List Row

variable {Q : ℕ}
structure Driver (Q : ℕ) where
  ask : Fin Q → Log → Option W
  finish : Log → W × W × W

def history (A : Driver Q) (H : W → W → W) (S : Fin Q → W → W) (salts : Fin Q → W) : ℕ → Log
  | 0 => []
  | t+1 =>
    let prev := history A H S salts t
    if ht : t < Q then
      let i := (⟨t,ht⟩ : Fin Q)
      match A.ask i prev with
      | none => prev
      | some m => (m,salts i,S i (input H (salts i) m)) :: prev
    else prev

def target (A : Driver Q) (H : W → W → W) (S : Fin Q → W → W) (s : Fin Q → W) (j : Fin Q) :=
  A.ask j (history A H S s j.val)

theorem before (A : Driver Q) (H : W → W → W) (S : Fin Q → W → W)
    (s s' : Fin Q → W) : ∀ t, (∀ i : Fin Q, i.val < t → s i = s' i) →
    history A H S s t = history A H S s' t
  | 0,_ => rfl
  | t+1,h => by
    have ih := before A H S s s' t (fun i hi => h i (by omega))
    simp only [history,ih]
    split <;> rename_i ht
    · rw [h ⟨t,ht⟩ (by simp)]
    · rfl

theorem commit (A : Driver Q) (H) (S) (s : Fin Q → W) (j : Fin Q) (challenge : W) :
    target A H S (Function.update s j challenge) j = target A H S s j := by
  unfold target
  rw [before A H S (Function.update s j challenge) s j.val (by
    intro i hi
    exact Function.update_of_ne (fun e => by subst i; omega) _ _)]

def row (A : Driver Q) (H) (S) (s : Fin Q → W) (j : Fin Q) :=
  (target A H S s j).map (fun m => (m,s j))

def hashWin (A : Driver Q) (H : W → W → W) (S) (s : Fin Q → W) (j : Fin Q) (challenge : W) :=
  let out := A.finish (history A H S (Function.update s j challenge) Q)
  ∃ m, target A H S s j = some m ∧ challenge = out.2.1 ∧ m ≠ out.1 ∧
    H challenge m = H out.2.1 out.1

/-- On the honest tape, the two-stage target adversary wins exactly at a
colliding row. Its first-stage target is independent of its challenge salt. -/
theorem hash_event (A : Driver Q) (H) (S) (s : Fin Q → W) (j : Fin Q) :
    let out := A.finish (history A H S s Q)
    hashWin A H S s j (s j) ↔ collision H out.2.1 out.1 (row A H S s j) := by
  classical
  simp only [hashWin,Function.update_eq_self,row,collision]
  cases he : target A H S s j with
  | none => simp [he]
  | some m => simp [he,and_assoc]; aesop

theorem split (A : Driver Q) (H) (S) (s : Fin Q → W) :
    let out := A.finish (history A H S s Q)
    (∀ i old r, row A H S s i = some (old,r) → old ≠ out.1) →
    fresh H out.2.1 out.1 (row A H S s) ∨ ∃ j, hashWin A H S s j (s j) := by
  intro out hn
  rcases RandomizedDigestSign.split H out.2.1 out.1 _ hn with h|⟨i,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨i,(hash_event A H S s i).2 h⟩

end Foundations.TargetDigestGame
