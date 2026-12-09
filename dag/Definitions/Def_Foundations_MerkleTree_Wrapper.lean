import Definitions.Def_Foundations_Impl_MerkleTree
import Definitions.Def_Foundations_MerkleDamgard_Wrapper

/-!
# The collision finder of Theorem 8.8 as an explicit machine around the ADS adversary

Boneh–Shoup (v0.6), Theorem 8.8 (p. 324): the collision finder `B` for the hash function `h`
runs the ADS adversary `A` on the same system parameter `Λ` and post-processes its output
`(y, 1^i, x, π, x', π')` by the extraction `post` (`Def_Foundations_Impl_MerkleTree`). As for
Merkle–Damgård (`Def_Foundations_MerkleDamgard_Wrapper`), `B` is

  `wrapper Q A = Carry.carry prepM A Q n`

(`Def_Foundations_Compose`), for any post-processing machine `Q`:

1. `prepM` (the framed tape program `MerkleDamgard.wrapProg`, here with the ADS parameter word,
   compiled by `XProg.toMachineT`) reads `B`'s input `encodeTuple [pw_h, Λ]` and writes
   `encodeTuple [encodeTuple [pw_ADS, Λ], Λ]` (`MerkleDamgard.wrapProg_law`);
2. `Carry.onFirst A n` runs `A` on `encodeTuple [pw_ADS, Λ]` while carrying `Λ` along, and outputs
   `encodeTuple [out, Λ]`, `out ← A`;
3. `Q` reads `encodeTuple [out, Λ]`.

**The interface of the post-processing** (`PostSpec q k implh f Q`): for every `Λ` the generator
may output and every word `out`, `Q.run (encodeTuple [out, Λ]) = PMF.pure (post q (f Λ) out)`.
`post` evaluates `h` only along the two climbs (`2(d + 1)` calls, at most `2(d + 1)` with a dummy
call where `extract` stops early); a machine with an explicit cost polynomial in the hash
machine's needs a loop over the hash machine (`Def_Foundations_Iterate` gives the unrolled one, of
cost `iterFactor ^ (2(d+1))`), and is not built here.

**Bounds.** Every `Λ` in the support of the generator has at most `T = setupTime implh` bits
(`MerkleDamgard.length_le_of_mem_setup`), so the input of `prepM` has at most `prepBound q k T`
bits and that of `onFirst` at most `carryBound q secBits T`.

## Main results

* **`isReduction_wrapper`**: if `PostSpec q k implh f Q`, then `wrapper … Q A` is a collision
  finder (`IsReduction`) around `A`, for every `A`;
* **`cost_wrapper_le`**: `cost (wrapper … Q A) ≤ wrapFactor … Q * cost A`, with the explicit
  factor `wrapFactor = Carry.carryFactor prepM Q n
  = 250000000000 · cost prepM · cost Q · (4 n + 15921400)`, `prepM` a fixed tape-program machine
  depending only on `q, k, λ` and `T`, and `n = carryBound q λ T`;
* `post_eq_nil_of_long` (`post` rejects outputs longer than `outBound q`), `exists_postSpec`:
  `PostSpec` is satisfiable (a table machine over the finitely many inputs that matter; its cost is
  not explicit, so it only rules out vacuity and gives the existential `reduction_exists`).
-/

namespace Foundations.MerkleTree

open SigabaNeo SigabaNeo.Tape Cslib Turing

/-! ### Lengths of tuples -/

theorem length_encodeTuple (xs : List (List Bool)) :
    (encodeTuple xs).length = (xs.map fun x => 2 * x.length + 1).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Prog.encodeTuple_cons, List.length_append, Prog.length_frame, ih]
    simp

theorem length_encodeTuple_eq (l : List (List Bool)) (n : ℕ) (h : ∀ a ∈ l, a.length = n) :
    (encodeTuple l).length = l.length * (2 * n + 1) := by
  induction l with
  | nil => simp [length_encodeTuple]
  | cons a l ih =>
    rw [Prog.encodeTuple_cons, List.length_append, Prog.length_frame]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [List.length_cons]
    rw [h1, h2]; ring

/-! ### The machines -/

section Machines

variable (q : Params) (k secBits : ℕ)

/-- The encoded parameters of the hash function. -/
def hPw : List Bool := CRHash.paramsWord (hParams q k)

/-- The encoded parameters of the Merkle tree scheme. -/
def adsPw : List Bool := ADS.paramsWord (adsParams q secBits)

/-- The bound on the inputs of the preparation, for system parameters of at most `T` bits. -/
def prepBound (T : ℕ) : ℕ := 2 * (hPw q k).length + 2 * T + 2

/-- The bound on the inputs of `onFirst`, for system parameters of at most `T` bits. -/
def carryBound (T : ℕ) : ℕ := 2 * (2 * (adsPw q secBits).length + 2 * T + 2) + 2 * T + 2

/-- The machine of the preparation. -/
noncomputable def prepM (T : ℕ) : Machine :=
  (MerkleDamgard.wrapProg (adsPw q secBits)).toMachineT 0 4 (prepBound q k T)

theorem prepM_run (T : ℕ) (Λ : List Bool) (hΛ : Λ.length ≤ T) :
    (prepM q k secBits T).run (encodeTuple [hPw q k, Λ]) =
      PMF.pure (encodeTuple [encodeTuple [adsPw q secBits, Λ], Λ]) := by
  obtain ⟨s, hs, h4⟩ := MerkleDamgard.wrapProg_law (adsPw q secBits) (hPw q k) Λ
  rw [prepM, XProg.run_toMachineT _ (MerkleDamgard.wrapProg_wf _) _ _ _ _
    (by rw [StreamCipher.length_encodeTuple_two, prepBound]; omega), hs, PMF.pure_map, h4]

theorem deterministic_prepM (T : ℕ) : (prepM q k secBits T).Deterministic :=
  XProg.deterministic_toMachineT _ (MerkleDamgard.wrapProg_coinFree _) _ _ _

/-- **The interface of the post-processing**: on `encodeTuple [out, Λ]`, for every system
parameter `Λ` the generator may output, `Q` outputs `post q (f Λ) out`. -/
def PostSpec (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool) (Q : Machine) :
    Prop :=
  ∀ Λ ∈ (CRHash.setup (hParams q k) implh).support, ∀ out : List Bool,
    Q.run (encodeTuple [out, Λ]) = PMF.pure (post q (f Λ) out)

/-- **The collision finder `B` of Theorem 8.8** around `A`, with the post-processing `Q`. -/
noncomputable def wrapper (implh : Impl CRHash.sig) (Q A : Machine) : Machine :=
  Carry.carry (prepM q k secBits (MerkleDamgard.setupTime implh)) A Q
    (carryBound q secBits (MerkleDamgard.setupTime implh))

/-- The explicit cost factor of the wrapper. -/
noncomputable def wrapFactor (implh : Impl CRHash.sig) (Q : Machine) : ℕ :=
  Carry.carryFactor (prepM q k secBits (MerkleDamgard.setupTime implh)) Q
    (carryBound q secBits (MerkleDamgard.setupTime implh))

/-- **The wrapper is a reduction** (`IsReduction`) around every `A`. -/
theorem isReduction_wrapper (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (Q : Machine) (hQ : PostSpec q k implh f Q) (A : Machine) :
    IsReduction q k secBits implh f A (wrapper q k secBits implh Q A) := by
  intro Λ hΛ
  have hT := MerkleDamgard.length_le_of_mem_setup _ implh Λ hΛ
  have e0 : CRHash.paramsWord (hParams q k) = hPw q k := rfl
  rw [e0, wrapper, Carry.run_carry_tuple _ _ _ _ _ _ [Λ]
    (prepM_run q k secBits _ Λ hT)
    (by rw [StreamCipher.length_encodeTuple_two, StreamCipher.length_encodeTuple_two,
      carryBound]; omega)]
  have e : adsPw q secBits = ADS.paramsWord (adsParams q secBits) := rfl
  rw [← e, ← PMF.bind_pure_comp]
  congr 1
  funext w
  exact hQ Λ hΛ w

/-- **The cost of the wrapper**: linear in the cost of `A`, with the explicit factor
`wrapFactor`. -/
theorem cost_wrapper_le (implh : Impl CRHash.sig) (Q A : Machine) :
    (wrapper q k secBits implh Q A).cost ≤ wrapFactor q k secBits implh Q * A.cost :=
  Carry.cost_carry_le _ _ _ _

theorem deterministic_wrapper (implh : Impl CRHash.sig) (Q A : Machine) (hQ : Q.Deterministic)
    (hA : A.Deterministic) : (wrapper q k secBits implh Q A).Deterministic :=
  Carry.deterministic_carry _ _ _ _ (deterministic_prepM _ _ _ _) hA hQ

end Machines

/-! ### The interface is satisfiable -/

/-- The length of the longest well-formed output of `A`:
`encodeTuple [y, 1^i, x, π, x', π']` with `|y| = t`, `i ≤ 2^d`, `|x| = |x'| = a` and
`|π| = |π'| = d (2t + 1)`. -/
def outBound (q : Params) : ℕ :=
  2 * (q.digestLen + 2 ^ q.depth + 2 * q.itemLen + 2 * (q.depth * (2 * q.digestLen + 1))) + 6

/-- `post` rejects every output longer than `outBound q`. -/
theorem post_eq_nil_of_long (q : Params) (g : List Bool → List Bool) (out : List Bool)
    (h : outBound q < out.length) : post q g out = [] := by
  unfold post
  split
  · next y iw x π x' π' hd =>
    have ho := (length_of_decodeArgs hd).2
    split
    · next ss ss' hss hss' =>
      have hp := length_of_decodeArgs hss
      have hp' := length_of_decodeArgs hss'
      split_ifs with hw
      · exfalso
        obtain ⟨hy, ⟨-, -, hi⟩, hx, hx', hs, hs'⟩ := hw
        have l1 := length_encodeTuple_eq ss _ hs
        have l2 := length_encodeTuple_eq ss' _ hs'
        rw [hp.2, hp.1] at l1
        rw [hp'.2, hp'.1] at l2
        rw [← ho, length_encodeTuple] at h
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
        unfold outBound at h
        rw [hy, hx, hx', l1, l2] at h
        omega
      · rfl
    · rfl
  · rfl

/-- **A post-processing machine exists** (a table over the finitely many inputs that matter: the
pairs `(out, Λ)` with `|Λ| ≤ setupTime implh` and `|out| ≤ outBound q`). Its cost is not
explicit; this only shows that `PostSpec` is satisfiable. -/
theorem exists_postSpec (q : Params) (k : ℕ) (implh : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool) :
    ∃ Q : Machine, Q.Deterministic ∧ PostSpec q k implh f Q := by
  classical
  let T := MerkleDamgard.setupTime implh
  let g : List Bool → List Bool := fun y =>
    if h : ∃ p : List Bool × List Bool, y = encodeTuple [p.1, p.2] ∧ p.2.length ≤ T ∧
        p.1.length ≤ outBound q then
      post q (f h.choose.2) h.choose.1 else []
  have hfin : ∃ b, {y | g y ≠ b}.Finite := by
    refine ⟨[], (List.finite_length_le Bool (2 * outBound q + 2 * T + 2)).subset ?_⟩
    intro y hy
    simp only [Set.mem_ofPred_eq, g] at hy ⊢
    split_ifs at hy with h
    · obtain ⟨hy1, hy2, hy3⟩ := h.choose_spec
      rw [hy1, StreamCipher.length_encodeTuple_two]
      omega
    · exact absurd rfl hy
  obtain ⟨Q, hdet, hQ⟩ := Machine.exists_of_almostConst
    (encIn := Function.Embedding.refl _) (encOut := Function.Embedding.refl _) hfin
  refine ⟨Q, hdet, fun Λ hΛ out => ?_⟩
  have hT : Λ.length ≤ T := MerkleDamgard.length_le_of_mem_setup _ implh Λ hΛ
  have hrun := hQ (encodeTuple [out, Λ])
  simp only [Function.Embedding.refl_apply] at hrun
  rw [hrun]
  congr 1
  simp only [g]
  split_ifs with h
  · obtain ⟨hy1, -, -⟩ := h.choose_spec
    have e1 := decodeTuple_encodeTuple [out, Λ]
    have e2 := decodeTuple_encodeTuple [h.choose.1, h.choose.2]
    simp only [List.length_cons, List.length_nil] at e1 e2
    rw [hy1, e2] at e1
    simp only [List.cons.injEq, and_true] at e1
    rw [e1.1, e1.2]
  · by_cases hl : out.length ≤ outBound q
    · exact absurd ⟨(out, Λ), rfl, hT, hl⟩ h
    · exact (post_eq_nil_of_long q _ out (by omega)).symm

end Foundations.MerkleTree
