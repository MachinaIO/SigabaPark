import Definitions.Def_Foundations_MerkleDamgard_Wrapper
import Definitions.Def_Foundations_PRFMAC_Machines

/-!
# The wrapper of Theorem 8.3 with a truncated collision finder

`Def_Foundations_MerkleDamgard_Wrapper` asks the post-processing `Q` to meet `PostSpec` on
`encodeTuple [out, Λ]` for **every** word `out`. A machine with a fixed clock cannot read an
arbitrarily long `out` (its run is cut by the clock), so an explicit `Q` of bounded cost cannot
meet `PostSpec` without a length guard reading only a prefix of its input, which the machine kits
of this DAG do not provide as a costed composition.

This file moves the guard to the adversary's side: `truncM q = fixM (4L+2) id []` (a constant
machine, correct on every input: it outputs `out` if `|out| ≤ 4L + 2` and `[]` otherwise) runs
after `A`, so `Q` only meets the **bounded** interface

  `PostSpecB q k implh f Q`: `Q.run (encodeTuple [out, Λ]) = pure (post q (f Λ) out)` for every
  `Λ` the generator may output and every `out` with `|out| ≤ 4L + 2`.

`post` already rejects longer outputs (`post_eq_nil_of_long`) and the empty word, so truncating
changes nothing (`post_cut`).

* `wrapperT q k λ implh Q A = wrapper q k λ implh Q (A.andThenLin (truncM q))`;
* `isReduction_wrapperT`: a wrapper (`IsReduction`) around `A` whenever `PostSpecB`;
* `cost_wrapperT_le`: cost at most `wrapFactor · 500000 · cost(truncM q) · cost A`;
* `postSpecB_of_postSpec`: `PostSpec` implies `PostSpecB`.
-/

namespace Foundations.MerkleDamgard

open SigabaNeo SigabaNeo.Tape Foundations.Glue

variable (q : Params) (k secBits : ℕ)

/-- The bound on the outputs that matter: a pair of messages of at most `L` bits. -/
def outBound : ℕ := 4 * q.maxLen + 2

/-- **The truncation**: `out` if `|out| ≤ 4L + 2`, the empty word otherwise. -/
noncomputable def truncM : Machine := fixM (outBound q) id []

theorem run_truncM (out : List Bool) :
    (truncM q).run out = PMF.pure (cut (outBound q) id [] out) := run_fixM _ _ _ _

theorem length_cut_le (out : List Bool) : (cut (outBound q) id [] out).length ≤ outBound q := by
  unfold cut; split_ifs with h
  · exact h
  · simp

theorem post_nil (g : List Bool → List Bool) : post q g [] = [] := by
  unfold post
  split
  · next M M' hd =>
    unfold decodeArgs at hd
    split_ifs at hd with hex
    obtain ⟨hl, he⟩ := Classical.choose_spec hex
    rw [Option.some.injEq] at hd
    rw [hd, Prog.encodeTuple_cons] at he
    exact absurd (congrArg List.length he) (by simp [Prog.length_frame])
  · rfl

theorem post_cut (g : List Bool → List Bool) (out : List Bool) :
    post q g (cut (outBound q) id [] out) = post q g out := by
  unfold cut
  split_ifs with h
  · rfl
  · rw [post_nil, post_eq_nil_of_long q g out (by unfold outBound at h; omega)]

/-- **The bounded interface of the post-processing.** -/
def PostSpecB (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool) (Q : Machine) :
    Prop :=
  ∀ Λ ∈ (CRHash.setup (hParams q k) implh).support, ∀ out : List Bool, out.length ≤ outBound q →
    Q.run (encodeTuple [out, Λ]) = PMF.pure (post q (f Λ) out)

theorem postSpecB_of_postSpec (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (Q : Machine) (h : PostSpec q k implh f Q) : PostSpecB q k implh f Q :=
  fun Λ hΛ out _ => h Λ hΛ out

/-- **The wrapper with the truncated collision finder.** -/
noncomputable def wrapperT (implh : Impl CRHash.sig) (Q A : Machine) : Machine :=
  wrapper q k secBits implh Q (A.andThenLin (truncM q))

/-- **The truncated wrapper is a reduction** under the bounded interface. -/
theorem isReduction_wrapperT (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (Q : Machine) (hQ : PostSpecB q k implh f Q) (A : Machine) :
    IsReduction q k secBits implh f A (wrapperT q k secBits implh Q A) := by
  intro Λ hΛ
  have hT := length_le_of_mem_setup _ implh Λ hΛ
  have e0 : CRHash.paramsWord (hParams q k) = hPw q k := rfl
  rw [e0, wrapperT, wrapper, Carry.run_carry_tuple _ _ _ _ _ _ [Λ]
    (prepM_run q k secBits _ Λ hT)
    (by rw [StreamCipher.length_encodeTuple_two, StreamCipher.length_encodeTuple_two,
      carryBound]; omega)]
  have e : mdPw q secBits = CRHash.paramsWord (mdParams q secBits) := rfl
  rw [← e, Machine.run_andThenLin, PMF.bind_bind, ← PMF.bind_pure_comp]
  congr 1
  funext w
  rw [run_truncM, PMF.pure_bind, hQ Λ hΛ _ (length_cut_le q w), post_cut]
  rfl

/-- **The cost of the truncated wrapper**: linear in the cost of `A`. -/
theorem cost_wrapperT_le (implh : Impl CRHash.sig) (Q A : Machine) :
    (wrapperT q k secBits implh Q A).cost ≤
      wrapFactor q k secBits implh Q * (500000 * (truncM q).cost) * A.cost := by
  have h1 := cost_wrapper_le q k secBits implh Q (A.andThenLin (truncM q))
  have h2 := Machine.cost_andThenLin_le_mul A (truncM q)
  have h3 : (A.andThenLin (truncM q)).cost ≤ 500000 * (truncM q).cost * A.cost := by
    calc _ ≤ 500000 * A.cost * (truncM q).cost := h2
      _ = _ := by ring
  calc (wrapperT q k secBits implh Q A).cost
      ≤ wrapFactor q k secBits implh Q * (A.andThenLin (truncM q)).cost := h1
    _ ≤ wrapFactor q k secBits implh Q * (500000 * (truncM q).cost * A.cost) :=
        Nat.mul_le_mul_left _ h3
    _ = _ := by ring

theorem deterministic_wrapperT (implh : Impl CRHash.sig) (Q A : Machine) (hQ : Q.Deterministic)
    (hA : A.Deterministic) : (wrapperT q k secBits implh Q A).Deterministic :=
  deterministic_wrapper q k secBits implh Q _ hQ
    (Carry.deterministic_andThenLin _ _ hA (deterministic_fixM _ _ _))

end Foundations.MerkleDamgard
