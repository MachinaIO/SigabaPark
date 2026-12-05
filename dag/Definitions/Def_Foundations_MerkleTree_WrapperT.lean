import Definitions.Def_Foundations_MerkleTree_Wrapper
import Definitions.Def_Foundations_MerkleDamgard_WrapperT

/-!
# The collision finder of Theorem 8.8 with a truncated ADS adversary

Boneh–Shoup (v0.6), Theorem 8.8 (p. 324). As for Merkle–Damgård
(`Def_Foundations_MerkleDamgard_WrapperT`): `Def_Foundations_MerkleTree_Wrapper` asks the
post-processing `Q` to meet `PostSpec` for **every** output word `out` of the ADS adversary, which
no machine with a fixed clock can do with an explicit cost. Here the constant machine
`truncM q = fixM (outBound q) id []` runs after `A` (outputs longer than `outBound q` become the
empty word), so `Q` only meets the **bounded** interface

  `PostSpecB q k implh f Q`: `Q.run (encodeTuple [out, Λ]) = pure (post q (f Λ) out)` for every
  `Λ` the generator may output and every `out` with `|out| ≤ outBound q`.

`post` rejects longer outputs (`post_eq_nil_of_long`) and the empty word (`post_nil`), so the
truncation changes nothing (`post_cut`).

* `wrapperT q k λ implh Q A = wrapper q k λ implh Q (A.andThenLin (truncM q))`;
* `isReduction_wrapperT`: a collision finder (`IsReduction`) around `A` whenever `PostSpecB`;
* `cost_wrapperT_le`: cost at most `wrapFactor · 500000 · cost(truncM q) · cost A`;
* `postSpecB_of_postSpec`.
-/

namespace Foundations.MerkleTree

open SigabaNeo SigabaNeo.Tape Foundations.Glue

variable (q : Params) (k secBits : ℕ)

/-- **The truncation**: `out` if `|out| ≤ outBound q`, the empty word otherwise. -/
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
  · next y iw x π x' π' hd =>
    have ho := (length_of_decodeArgs hd).2
    exact absurd (congrArg List.length ho) (by simp [Prog.encodeTuple_cons, Prog.length_frame])
  · rfl

theorem post_cut (g : List Bool → List Bool) (out : List Bool) :
    post q g (cut (outBound q) id [] out) = post q g out := by
  unfold cut
  split_ifs with h
  · rfl
  · rw [post_nil, post_eq_nil_of_long q g out (by omega)]

/-- **The bounded interface of the post-processing.** -/
def PostSpecB (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool) (Q : Machine) :
    Prop :=
  ∀ Λ ∈ (CRHash.setup (hParams q k) implh).support, ∀ out : List Bool, out.length ≤ outBound q →
    Q.run (encodeTuple [out, Λ]) = PMF.pure (post q (f Λ) out)

theorem postSpecB_of_postSpec (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (Q : Machine) (h : PostSpec q k implh f Q) : PostSpecB q k implh f Q :=
  fun Λ hΛ out _ => h Λ hΛ out

/-- **The collision finder with the truncated ADS adversary.** -/
noncomputable def wrapperT (implh : Impl CRHash.sig) (Q A : Machine) : Machine :=
  wrapper q k secBits implh Q (A.andThenLin (truncM q))

/-- **The truncated wrapper is a reduction** under the bounded interface. -/
theorem isReduction_wrapperT (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (Q : Machine) (hQ : PostSpecB q k implh f Q) (A : Machine) :
    IsReduction q k secBits implh f A (wrapperT q k secBits implh Q A) := by
  intro Λ hΛ
  have hT := MerkleDamgard.length_le_of_mem_setup _ implh Λ hΛ
  have e0 : CRHash.paramsWord (hParams q k) = hPw q k := rfl
  rw [e0, wrapperT, wrapper, Carry.run_carry_tuple _ _ _ _ _ _ [Λ]
    (prepM_run q k secBits _ Λ hT)
    (by rw [StreamCipher.length_encodeTuple_two, StreamCipher.length_encodeTuple_two,
      carryBound]; omega)]
  have e : adsPw q secBits = ADS.paramsWord (adsParams q secBits) := rfl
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

end Foundations.MerkleTree
