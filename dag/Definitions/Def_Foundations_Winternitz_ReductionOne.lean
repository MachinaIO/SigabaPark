import Definitions.Def_Foundations_Impl_Winternitz

/-!
# The Winternitz reduction with the fixed query `1^1` (for `f` a permutation of `{0,1}^n`)

Boneh–Shoup (v0.6), Theorem 14.4. The reduction `B` of `Def_Foundations_Impl_Winternitz`
(`ReductionLaw`) queries the challenger of Attack Game 14.1 with `1^L`, the level `L` of its
random position: its query depends on its own coins, which none of the fetch transformers of
this DAG (`Def_Foundations_QFetch`, `Def_Foundations_InputSubmit`, `Def_Foundations_OutQuery`:
a fixed word, the input, the output) provides.

When `f` is **injective and length-preserving on `{0,1}^n`** (the hypothesis of the security
theorem), it is a permutation of `{0,1}^n`, so `f^{(L)}(x)` and `f(x)` are both uniform for a
uniform `x` (`map_uniformWord_of_bij`). Then `B` may always query `1^1` and use the answer
`y = f(x)` as the level-`L` value of chain `a`: an `f`-preimage of it wins the game with `j = 1`.
`ReductionLaw1` is this law (`redJ1`: `y = f(x)`, challenger state `some (f x)`), and
`reductionLaw_of_one` turns it into `ReductionLaw`, so `oneTimeSecure_of_reduction` applies to a
`B` whose first action is the fixed query `1^1` (as the Lamport machine `LamportR.machB`).
-/

namespace Foundations.Winternitz

open SigabaNeo Cslib
open scoped ENNReal

/-- A word of length `n` has probability `2^{−n}`. -/
theorem uniformWord_apply_of_length {n : ℕ} {w : List Bool} (hw : w.length = n) :
    uniformWord n w = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have h := BitString.uniformList_map_apply id n w
  rw [PMF.map_id] at h
  show BitString.uniformList n w = _
  rw [h, Finset.card_eq_one.mpr ⟨fun i : Fin n => w.get (i.cast hw.symm), ?_⟩]
  · simp [div_eq_mul_inv]
  · ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, id]
    constructor
    · rintro rfl
      funext i
      simp
    · rintro rfl
      subst hw
      exact List.ofFn_get w

theorem uniformWord_apply_of_ne {n : ℕ} {w : List Bool} (hw : w.length ≠ n) :
    uniformWord n w = 0 :=
  (PMF.apply_eq_zero_iff _ _).2 fun h => hw (BitString.length_of_mem_support_uniformList h)

/-- **A permutation of `{0,1}^n` preserves the uniform law.** -/
theorem map_uniformWord_of_bij {n : ℕ} {h : List Bool → List Bool} (hl : LenPres n h)
    (hi : InjOn n h) : (uniformWord n).map h = uniformWord n := by
  have hfin := List.finite_length_eq Bool n
  have hbij : Set.BijOn h {l | l.length = n} {l | l.length = n} :=
    (hfin.injOn_iff_bijOn_of_mapsTo (fun x hx => hl x hx)).1
      (fun x hx x' hx' e => hi x x' hx hx' e)
  ext y
  rw [PMF.map_apply]
  by_cases hy : y.length = n
  · obtain ⟨x₀, hx₀, rfl⟩ := hbij.surjOn hy
    have hx₀' : x₀.length = n := hx₀
    rw [tsum_eq_single x₀]
    · simp [uniformWord_apply_of_length hx₀', uniformWord_apply_of_length (hl x₀ hx₀')]
    · intro x hx
      by_cases hxl : x.length = n
      · rw [if_neg]
        intro e
        exact hx (hi _ _ hxl hx₀' e.symm)
      · rw [uniformWord_apply_of_ne hxl]
        simp
  · rw [uniformWord_apply_of_ne hy]
    refine ENNReal.tsum_eq_zero.2 fun x => ?_
    by_cases hxl : x.length = n
    · rw [if_neg]
      intro e
      exact hy (e ▸ hl x hxl)
    · rw [uniformWord_apply_of_ne hxl]
      simp

/-- `B`'s run for the position `j` with the fixed query `1^1`: `y = f(x)` is used as the level-`L`
value of chain `⌊j/d⌋`. -/
noncomputable def redJ1 (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (A : Machine 1) (j : ℕ) : PMF (List Bool × Option (List Bool)) :=
  (Lamport.uniformWords p.len p.chains).bind fun xs => (uniformWord p.len).bind fun x =>
    (simRun p f P j xs (f x) A).map fun r => (post p j r.1, some (f x))

/-- **The reduction law with the fixed query `1^1`.** -/
def ReductionLaw1 (p : Params) (q : IterOneWay.Params) (g : Impl IterOneWay.sig)
    (f : List Bool → List Bool) (P : List Bool → List ℕ) (ρ : PMF ℕ) (A B : Machine 1) : Prop :=
  B.runWith (IterOneWay.iowOracle q g) (IterOneWay.paramsWord q) none = ρ.bind (redJ1 p f P A)

theorem bind_iterate_eq (n L : ℕ) {f : List Bool → List Bool} (hfl : LenPres n f)
    (hinj : InjOn n f) {X : Type} (K : List Bool → PMF X) :
    (uniformWord n).bind (fun x => K (f^[L] x)) = (uniformWord n).bind (fun x => K (f x)) := by
  have h1 := map_uniformWord_of_bij (iterate_len hfl L) (fun x x' hx hx' e =>
    iterate_inj hfl hinj L x x' hx hx' e)
  have h2 := map_uniformWord_of_bij hfl hinj
  rw [show (fun x => K (f^[L] x)) = K ∘ f^[L] from rfl, show (fun x => K (f x)) = K ∘ f from rfl,
    ← PMF.bind_map, ← PMF.bind_map, h1, h2]

/-- For `f` a permutation of `{0,1}^n`, `B`'s run with the query `1^1` has the law of its run
with the query `1^L`. -/
theorem redJ_eq_redJ1 (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (hfl : LenPres p.len f) (hinj : InjOn p.len f) (A : Machine 1) (j : ℕ) :
    redJ p f P A j = redJ1 p f P A j := by
  unfold redJ redJ1
  congr 1
  funext xs
  exact bind_iterate_eq p.len (levelOf p j) hfl hinj
    (fun y => (simRun p f P j xs y A).map fun r => (post p j r.1, some y))

/-- **`ReductionLaw1` gives `ReductionLaw`** (for `f` a permutation of `{0,1}^n`). -/
theorem reductionLaw_of_one (p : Params) (q : IterOneWay.Params) (g : Impl IterOneWay.sig)
    (f : List Bool → List Bool) (P : List Bool → List ℕ) (hfl : LenPres p.len f)
    (hinj : InjOn p.len f) (ρ : PMF ℕ) (A B : Machine 1) (h : ReductionLaw1 p q g f P ρ A B) :
    ReductionLaw p q g f P ρ A B := by
  unfold ReductionLaw
  rw [h]
  congr 1
  funext j
  exact (redJ_eq_redJ1 p f P hfl hinj A j).symm

end Foundations.Winternitz
