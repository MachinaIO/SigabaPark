import Definitions.Def_Foundations_GenericLog
import CslibFrontier.Crypto.Computational.GenericGroup.Basic
import CslibFrontier.Languages.Probabilistic.RandomPermutation
import CslibFrontier.Probability.UniformEmbedding

/-! # Exact lazy simulation of the generic-group oracle
Boneh–Shoup v0.6, Theorem 16.3, equation (16.7), pp. 693–694. A fixed injection of
exponents into the finite label space is randomized by an independent uniform permutation.
Inverse permutation queries handle arbitrary adversarial labels, including labels outside
the image. An arbitrary deterministic query program models an adversary with fixed private
coins. The equality holds for every secret exponent, so it can also be averaged over coins
and exponents. The lazy permutation cache includes rejected labels as well as group labels.
-/

namespace Foundations.GenericLogLazy
open Cslib Cslib.Crypto.GenericGroup Cslib.RandomPermutation
open Cslib.Probability

variable {q : ℕ} {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] [NeZero q]

/-- A uniform permutation of the label space randomizes any fixed public injection uniformly. -/
theorem map_embed (e : ZMod q ↪ S) :
    permTupleKernel (PMF.uniformOfFintype (Equiv.Perm S)) e =
      @PMF.uniformOfFintype (ZMod q ↪ S) _ ⟨e⟩ := by
  classical
  letI : Nonempty (ZMod q ↪ S) := ⟨e⟩
  let μ := PMF.uniformOfFintype (Equiv.Perm S)
  let K := permTupleKernel (T := ZMod q) μ
  have same (f : ZMod q ↪ S) : K f = K e := by
    obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair e f e.injective f.injective
    have hp : μ.map (Equiv.mulRight σ) = μ := PMF.uniformOfFintype_map_equiv _
    change μ.map _ = μ.map _
    conv_rhs => arg 2; rw [← hp]
    rw [PMF.map_comp]
    congr 1
    funext π
    ext a
    exact congrArg π (hs a).symm
  have stat := isStationary_permTupleKernel (T := ZMod q) μ
  change (PMF.uniformOfFintype (ZMod q ↪ S)).bind K = _ at stat
  calc
    K e = (PMF.uniformOfFintype (ZMod q ↪ S)).bind (fun _ => K e) := (PMF.bind_const ..).symm
    _ = _ := (congrArg _ (funext same)).symm.trans stat

abbrev Adv (q : ℕ) (S : Type) := S → S → OracleComp (GroupOracleSpec q S) (ZMod q)

/-- A group operation looks up both labels backwards and encodes the resulting exponent forwards. -/
noncomputable def relay (e : ZMod q ↪ S) :
    (g : GroupQuery q S) → OracleComp (PermOracleSpec S) (GroupOracleSpec q S g)
  | .label b => OracleComp.query (.forward (e b))
  | .op l r k j => do
    let u ← OracleComp.query (.inverse l)
    let v ← OracleComp.query (.inverse r)
    match Function.partialInv e u, Function.partialInv e v with
    | some b, some c => return some (← OracleComp.query (.forward (e (k*b+j*c))))
    | _, _ => return none

noncomputable def compiled (e : ZMod q ↪ S) (a : ZMod q) (A : Adv q S) :
    OracleComp (PermOracleSpec S) (ZMod q) := do
  let g ← OracleComp.query (.forward (e 1))
  let u ← OracleComp.query (.forward (e a))
  OracleComp.interpret (relay e) (A g u)

noncomputable def real (e : ZMod q ↪ S) (a : ZMod q) (A : Adv q S) : PMF (ZMod q) :=
  OracleComp.interpret (fun z => PMF.pure (Cslib.Crypto.GenericGroup.answer q S e z))
    (A (e 1) (e a))

private theorem decode_comp (e : ZMod q ↪ S) (π : Equiv.Perm S) (v : S) :
    Function.partialInv e (π.symm v) =
      Function.partialInv ((Equiv.refl (ZMod q)).embeddingCongr π e) v := by
  classical
  unfold Function.partialInv
  split <;> split
  · rename_i hl hr
    congr 1
    apply e.injective
    exact hl.choose_spec.trans ((π.symm_apply_eq.mpr hr.choose_spec.symm))
  · rename_i hl hr
    exact False.elim (hr ⟨_, π.eq_symm_apply.mp hl.choose_spec⟩)
  · rename_i hl hr
    exact False.elim (hl ⟨_, π.eq_symm_apply.mpr hr.choose_spec⟩)
  · rfl

private theorem eval_compiled (e : ZMod q ↪ S) (π : Equiv.Perm S) (a : ZMod q) (A : Adv q S) :
    OracleComp.interpret (fun z => PMF.pure (evalPerm π z)) (compiled e a A) =
      real ((Equiv.refl (ZMod q)).embeddingCongr π e) a A := by
  simp only [compiled, OracleComp.interpret_bind, OracleComp.interpret_query,
    PMF.monad_bind_eq_bind, PMF.pure_bind, real, OracleComp.interpret_interpret]
  congr 1
  funext z
  cases z with
  | label b => simp [relay, evalPerm, Cslib.Crypto.GenericGroup.answer]
  | op l r k j =>
    simp only [relay, OracleComp.interpret_bind, OracleComp.interpret_query,
      PMF.monad_bind_eq_bind, PMF.pure_bind, evalPerm, Cslib.Crypto.GenericGroup.answer,
      decode_comp]
    cases hl : Function.partialInv ((Equiv.refl (ZMod q)).embeddingCongr π e) l <;>
      cases hr : Function.partialInv ((Equiv.refl (ZMod q)).embeddingCongr π e) r <;>
      simp [hl,hr,evalPerm]

theorem real_eq_lazy (e : ZMod q ↪ S) (a : ZMod q) (A : Adv q S) :
    (@PMF.uniformOfFintype (ZMod q ↪ S) _ ⟨e⟩).bind (fun L => real L a A) =
      ((OracleComp.interpret RandomPermutation.answer (compiled e a A)).run []).map Prod.fst := by
  rw [← uniform_interpret_eq_lazy, ← map_embed e, permTupleKernel_eq, PMF.bind_map]
  exact congrArg _ (funext fun π => (eval_compiled e π a A).symm)

private theorem relay_limit (e : ZMod q ↪ S) (z : GroupQuery q S) :
    (relay e z).IsQueryBounded 3 := by
  cases z with
  | label b => exact (OracleComp.IsCostBounded.query _).mono (by decide)
  | op l r k j =>
    apply OracleComp.IsCostBounded.liftBind _ _ 2
    intro u
    apply OracleComp.IsCostBounded.liftBind _ _ 1
    intro v
    split
    · exact .liftBind _ _ 0 (fun _ => .pure _ 0)
    · exact .pure _ 1

theorem compiled_limit (e : ZMod q ↪ S) (a : ZMod q) (A : Adv q S) (T : ℕ)
    (hA : ∀ g u, (A g u).IsQueryBounded T) :
    (compiled e a A).IsQueryBounded (3*T+2) := by
  have limit {β : Type} {P : OracleComp (GroupOracleSpec q S) β} {n : ℕ}
      (h : P.IsQueryBounded n) : (OracleComp.interpret (relay e) P).IsQueryBounded (3*n) := by
    induction h with
    | pure a n => simp only [OracleComp.interpret_pure]; exact .pure _ _
    | liftBind z cont n hc ih =>
      rw [OracleComp.interpret_bind, OracleComp.interpret_query]
      exact (show 3 + 3*n = 3*(n+1) by omega) ▸ (relay_limit e z).bind ih
  exact .liftBind _ _ _ fun g => .liftBind _ _ _ fun u => limit (hA g u)

theorem cache_limit (e : ZMod q ↪ S) (a : ZMod q) (A : Adv q S) (T : ℕ)
    (hA : ∀ g u, (A g u).IsQueryBounded T) (result : ZMod q) (cache : Cache S)
    (hr : (result,cache) ∈ ((OracleComp.interpret RandomPermutation.answer
      (compiled e a A)).run []).support) : cache.length ≤ 3*T+2 := by
  suffices h : _ from (by simpa using (compiled_limit e a A T hA).measure_le RandomPermutation.answer List.length h hr)
  intro z s r s' hm
  cases z <;> dsimp only [RandomPermutation.answer] at hm <;> split at hm
  all_goals
    first
    | simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rw [hm.2]
      exact Nat.le_succ _
    | split at hm <;> simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hm <;>
        obtain ⟨v, _, _, hs⟩ := hm <;> rw [← hs] <;> exact le_rfl

end Foundations.GenericLogLazy
