import Definitions.Def_Foundations_GenericLogLazy

/-! # From arbitrary generic labels to a permutation on the exponents
Boneh–Shoup v0.6, Theorem 16.3, pp. 693–695. Revealing the valid label range
to a relay lets it answer malformed input labels immediately and translate valid
queries through a permutation of the exponents. Averaging over a uniform injection
and independent uniform permutation recovers the original random injection.
The result preserves the adversary output law and its group-query bound.
-/

namespace Foundations.GenericLogRange
open Cslib Cslib.Crypto.GenericGroup Cslib.Probability

variable {q : ℕ} [NeZero q] {S : Type} [Fintype S] [DecidableEq S]

/-- Restrict a query on arbitrary labels to the public valid range of an injection. The
adversary still receives the original labels. Invalid input labels get their exact rejection. -/
noncomputable def relay (e : ZMod q ↪ S) :
    (z : GroupQuery q S) → OracleComp (GroupOracleSpec q (ZMod q)) (GroupOracleSpec q S z)
  | .label b => e <$> OracleComp.query (spec := GroupOracleSpec q (ZMod q)) (.label b)
  | .op l r k j =>
    match Function.partialInv e l, Function.partialInv e r with
    | some u,some v => (Option.map e) <$> OracleComp.query (spec := GroupOracleSpec q (ZMod q)) (.op u v k j)
    | _,_ => pure none

noncomputable def restrict (e : ZMod q ↪ S) (A : GenericLogLazy.Adv q S) :
    GenericLogLazy.Adv q (ZMod q) :=
  fun g u => OracleComp.interpret (relay e) (A (e g) (e u))

theorem bounded (e : ZMod q ↪ S) (A : GenericLogLazy.Adv q S) (T : ℕ)
    (h : ∀ g u, (A g u).IsQueryBounded T) :
    ∀ g u, ((restrict e A) g u).IsQueryBounded T := by
  intro g u
  apply OracleComp.IsCostBounded.interpret _ (h _ _)
  intro z
  cases z with
  | label b => simp [relay, OracleComp.IsCostBounded.query]
  | op l r k j =>
    cases h₁ : Function.partialInv e l <;> cases h₂ : Function.partialInv e r <;>
      simp only [relay,h₁,h₂] <;> first | exact .pure _ _ |
        exact (OracleComp.isCostBounded_map_iff ..).mpr (OracleComp.IsCostBounded.query _)

private theorem inv_perm (π : Equiv.Perm (ZMod q)) (v : ZMod q) :
    Function.partialInv π v = some (π.symm v) := by
  have h := Function.partialInv_left π.injective (π.symm v)
  simpa using h

private theorem inv_precomp (e : ZMod q ↪ S) (π : Equiv.Perm (ZMod q)) (v : S) :
    Function.partialInv (π.toEmbedding.trans e) v =
      (Function.partialInv e v).map π.symm := by
  classical
  unfold Function.partialInv
  split <;> split
  · rename_i hl hr
    congr 1
    apply π.injective
    simpa using e.injective (hl.choose_spec.trans hr.choose_spec.symm)
  · rename_i hl hr
    exact False.elim (hr ⟨_,hl.choose_spec⟩)
  · rename_i hl hr
    exact False.elim (hl ⟨π.symm hr.choose, by simpa using hr.choose_spec⟩)
  · rfl

theorem fixed_eq (e : ZMod q ↪ S) (π : Equiv.Perm (ZMod q)) (a : ZMod q) (A : GenericLogLazy.Adv q S) :
    GenericLogLazy.real (π.toEmbedding.trans e) a A =
      GenericLogLazy.real π.toEmbedding a (restrict e A) := by
  unfold GenericLogLazy.real restrict
  rw [OracleComp.interpret_interpret]
  congr 1
  funext z
  cases z with
  | label b => simp [relay,answer]
  | op l r k j =>
    simp only [relay,answer,inv_precomp]
    cases hl : Function.partialInv e l <;> cases hr : Function.partialInv e r <;>
      simp [answer,inv_perm]

theorem mixed_eq (e₀ : ZMod q ↪ S) (a : ZMod q) (A : GenericLogLazy.Adv q S) :
    (@PMF.uniformOfFintype (ZMod q ↪ S) _ ⟨e₀⟩).bind (fun e => GenericLogLazy.real e a A) =
    (@PMF.uniformOfFintype (ZMod q ↪ S) _ ⟨e₀⟩).bind (fun e =>
      (PMF.uniformOfFintype (Equiv.Perm (ZMod q))).bind fun π =>
        GenericLogLazy.real π.toEmbedding a (restrict e A)) := by
  classical
  letI : Nonempty (ZMod q ↪ S) := ⟨e₀⟩
  let μ := @PMF.uniformOfFintype (ZMod q ↪ S) _ ⟨e₀⟩
  let ρ := PMF.uniformOfFintype (Equiv.Perm (ZMod q))
  change μ.bind _ = μ.bind _
  conv_rhs => rw [PMF.bind_comm]
  have inner (π : Equiv.Perm (ZMod q)) :
      (μ.bind fun e => GenericLogLazy.real π.toEmbedding a (restrict e A)) =
        μ.bind fun e => GenericLogLazy.real e a A := by
    simp_rw [← fixed_eq]
    let shift := π.symm.embeddingCongr (Equiv.refl S)
    have hp : μ.map shift = μ := PMF.uniformOfFintype_map_equiv _
    conv_rhs => arg 1; rw [← hp]
    rw [PMF.bind_map]
    rfl
  simpa only [inner, PMF.bind_const]

end Foundations.GenericLogRange
