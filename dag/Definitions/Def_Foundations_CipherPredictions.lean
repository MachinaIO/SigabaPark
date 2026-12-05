import Definitions.Def_Foundations_Cipher
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool

/-! Probability laws for the single-challenge reductions in Boneh–Shoup,
Theorems 2.7–2.9. Each comparison uses the supplied cipher's keyed encryption
law. Sampling the challenge and running the test are expressed as PMF binds. -/

namespace Foundations.CipherPredictions

open SigabaNeo Cslib.Probability.PMF
open scoped ENNReal

/-- Internet roulette's four wagers, numbered high, low, even, odd. -/
def wins (r : Fin 37) (b : Fin 4) : Bool :=
  decide (r.val ≠ 0) && match b.val with
  | 0 => decide (18 < r.val)
  | 1 => decide (r.val ≤ 18)
  | 2 => decide (r.val % 2 = 0)
  | _ => decide (r.val % 2 = 1)

/-- The named message and dummy branches of the one-challenge guessing experiment. -/
noncomputable def wager {M B : Type} [Fintype M] [Nonempty M]
    (p : Cipher.Params) (impl : Impl Cipher.sig) (encode : M → List Bool)
    (guess : List Bool → PMF B) (win : M → B → Bool) (challenge : M → PMF M) : PMF Bool :=
  (uniformOfFintype M).bind fun r => (challenge r).bind fun m =>
    ((Cipher.cipherLaw p impl (encode m)).bind guess).map (win r)

theorem independent {M B : Type} [Fintype M] [Nonempty M] (p : Cipher.Params)
    (impl : Impl Cipher.sig) (encode : M → List Bool) (guess : List Bool → PMF B)
    (win : M → B → Bool) (dummy : PMF M) (c : ℝ≥0∞)
    (h : ∀ b, ((uniformOfFintype M).map (fun r => win r b)) true = c) :
    wager p impl encode guess win (fun _ => dummy) true = c := by
  let U := uniformOfFintype M
  let bets := dummy.bind fun m => (Cipher.cipherLaw p impl (encode m)).bind guess
  have e : wager p impl encode guess win (fun _ => dummy) =
      U.bind (fun r => bets.bind (fun b => PMF.pure (win r b))) := by
    simp [wager,U,bets,PMF.bind_bind,PMF.map,Function.comp_def]
  rw [e,PMF.bind_comm]
  exact bind_apply_of_forall bets h

def flip {L : ℕ} : (Bool × (Fin L → Bool)) ≃ (Bool × (Fin L → Bool)) where
  toFun x := (!x.1,x.2)
  invFun x := (!x.1,x.2)
  left_inv := by rintro ⟨b,x⟩; cases b <;> rfl
  right_inv := by rintro ⟨b,x⟩; cases b <;> rfl

def parity {L : ℕ} (m : Bool × (Fin L → Bool)) : Bool :=
  m.1 ^^ ((List.ofFn m.2).foldl Bool.xor false)

theorem parity_flip {L : ℕ} (x : Bool × (Fin L → Bool)) : parity (flip x) = !parity x := by
  rcases x with ⟨b,w⟩
  cases b <;> cases h : (List.ofFn w).foldl Bool.xor false <;> simp [parity,flip,h]

/-- Apply the encryption machines from innermost to outermost. -/
noncomputable def layers (p : Cipher.Params) (impl : Impl Cipher.sig) :
    List (List Bool) → List Bool → PMF (List Bool)
  | [], m => PMF.pure m
  | k::ks, m => (Cipher.enc p impl k m).bind (layers p impl ks)

theorem layers_append (p : Cipher.Params) (impl : Impl Cipher.sig) (ks ts : List (List Bool))
    (m : List Bool) : layers p impl (ks++ts) m =
      (layers p impl ks m).bind (layers p impl ts) := by
  induction ks generalizing m with
  | nil => simp [layers]
  | cons k ks ih =>
    simp only [List.cons_append,layers,PMF.bind_bind]
    exact congrArg _ (funext ih)

end Foundations.CipherPredictions
