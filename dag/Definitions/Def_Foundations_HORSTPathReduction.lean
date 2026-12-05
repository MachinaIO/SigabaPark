import Definitions.Def_Foundations_HORSTPathFinder
import Definitions.Def_Foundations_HORSInversion

/-! # Individual-path HORST security from HORS inversion and compression collisions

The HORS adversary constructs the public root and supplies the genuine
per-leaf authentication paths for its signing query. A second adversary samples the HORS
secrets itself and extracts two compression inputs from an inconsistent
accepted opening. The two experiments use the same distribution of keys. -/
set_option maxHeartbeats 300000
namespace Foundations.HORSTPathReduction
open HORST HORSTFrontierFinder
variable {M X Y : Type} {d : ℕ} [DecidableEq M] [DecidableEq Y]
abbrev Opening (S : Finset (Index d)) (X Y : Type) := (i : S) → X × List Y
structure Adversary (P : M → Finset (Index d)) (X Y : Type) where
  ask : Y → M
  forge : (root : Y) → Opening (P (ask root)) X Y → (m : M) × Opening (P m) X Y

variable (P : M → Finset (Index d)) (f : X → Y) (h : Y × Y → Y) (A : Adversary P X Y)

def result (pk : Index d → Y) (openings : (i : P (A.ask (tree h d pk))) → X) :=
  A.forge (tree h d pk) (fun i => (openings i,siblings h d pk i))

def base : OneQuery P X Y where
  ask pk := A.ask (tree h d pk)
  forge pk w := let z := result P h A pk w; ⟨z.1,fun i => (z.2 i).1⟩

def view (sk : Index d → X) :=
  result P h A (f ∘ sk) (sign P sk (A.ask (tree h d (f ∘ sk))))

def accept (sk : Index d → X) :=
  let v := view P f h A sk
  v.1≠A.ask (tree h d (f ∘ sk)) ∧
    treeVerify P f h (tree h d (f ∘ sk)) v.1 v.2

noncomputable def wrong (sk : Index d → X) :=
  let v := view P f h A sk
  (Finset.univ.toList : List (P v.1)).find? fun i => decide (f (v.2 i).1≠f (sk i))

noncomputable def collider (sk : Index d → X) : Option (Pair Y) :=
  let v := view P f h A sk
  (wrong P f h A sk).bind fun i =>
    HORSTPathFinder.find h d (f ∘ sk) i (f (v.2 i).1) (v.2 i).2

theorem split [LinearOrder (Index d)] (ell : ℕ) (hw : ∀ m,(P m).card=ell) (inj : Function.Injective P)
    (sk : Index d → X) (ok : accept P f h A sk) :
    (winningIndex P f (base P h A) sk).isSome ∨ wins h (collider P f h A sk) := by
  classical
  let v := view P f h A sk
  cases e : wrong P f h A sk with
  | none =>
    have eq (i : P v.1) : f (v.2 i).1=f (sk i) := by
      unfold wrong at e
      have hh := List.find?_eq_none.mp e i (by simp)
      simpa [v] using hh
    exact Or.inl ((isSome_win P f (base P h A) ell hw inj sk).2 ⟨ok.1,eq⟩)
  | some i =>
    have neq : f (v.2 i).1≠f (sk i) := by
      have es := List.find?_some (p := fun i : P v.1 => decide (f (v.2 i).1≠f (sk i))) (by exact e : (Finset.univ.toList : List (P v.1)).find? _ = some i)
      exact of_decide_eq_true es
    right
    unfold collider
    rw [e];simp only [Option.bind_some]
    exact HORSTPathFinder.extracts h d (f ∘ sk) i _ _ (ok.2 i) neq

open Classical in
noncomputable def bit (p : Prop) : ℕ := if p then 1 else 0

theorem advantage [LinearOrder (Index d)] [Fintype X] [Nonempty X] {R : Type} [Fintype R] [Nonempty R]
    (drivers : R → Adversary P X Y) (ell : ℕ) (hw : ∀ m,(P m).card=ell) (inj : Function.Injective P)
    :
    let N := Fintype.card (Index d)
    let den : ℚ := Fintype.card R * Fintype.card (Index d → X)
    let forg := ∑ r,∑ sk : Index d → X,bit (accept P f h (drivers r) sk)
    let col := ∑ r,∑ sk : Index d → X,bit (wins h (collider P f h (drivers r) sk))
    let inv := ∑ r,∑ j : Index d,∑ z : X × (Index d → X),
      if RevealInversion.wins f (f z.1) (inverter P f (base P h (drivers r)) (f z.1) z.2 j) then (1 : ℕ) else 0
    (forg : ℚ)/den ≤ (col : ℚ)/den + N*((inv : ℚ)/(Fintype.card R*N*Fintype.card X*Fintype.card (Index d → X))) := by
  classical
  intro N den forg col inv
  let good := ∑ r,∑ sk : Index d → X,if (winningIndex P f (base P h (drivers r)) sk).isSome then (1 : ℕ) else 0
  have sum : forg≤col+good := by
    dsimp only [forg,col,good]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum;intro r _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum;intro sk _
    by_cases a : accept P f h (drivers r) sk
    · rcases split P f h (drivers r) ell hw inj sk a with hc|hc <;> simp [bit,a,hc]
    · simp [bit,a]

  have eq : (good:ℚ)/den = N*((inv:ℚ)/(Fintype.card R*N*Fintype.card X*Fintype.card (Index d → X))) := by
    let B : R → OneQuery P X Y := fun r => base P h (drivers r)
    have hh := HORST.advantage P f B
    dsimp only at hh
    dsimp only [good,den,inv,N]
    unfold B at hh
    refine Eq.mp ?_ hh
    congr! (postTransparency := .reducible)
  rw [← eq,← add_div]
  apply div_le_div_of_nonneg_right _ (by unfold den;positivity)
  exact_mod_cast sum

end Foundations.HORSTPathReduction
