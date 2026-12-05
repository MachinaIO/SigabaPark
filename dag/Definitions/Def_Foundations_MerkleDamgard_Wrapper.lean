import Definitions.Def_Foundations_Impl_MerkleDamgard
import Definitions.Def_Foundations_StreamCipher_Machines
import SigabaNeoStd.Machines.FromPolyTime
import Mathlib.Data.Set.Finite.List

/-!
# The wrapper of Theorem 8.3 as an explicit machine around the collision finder

Boneh–Shoup (v0.6), Theorem 8.3 (p. 297): the collision finder `B` for the compression function
runs the collision finder `A` for `H_MD` on the same system parameter `Λ` and post-processes its
output `(M, M')` by the backward scan `extract`. This file builds `B` as

  `wrapper Q A = Carry.carry prepM A Q n`

(`Def_Foundations_Compose`), for any post-processing machine `Q`:

1. `prepM` (the framed tape program `wrapProg`, `XProg 8`, compiled by `XProg.toMachineT`) reads
   `B`'s input `encodeTuple [pw_h, Λ]` and writes `encodeTuple [encodeTuple [pw_MD, Λ], Λ]`
   (`wrapProg_law`), `pw_h`, `pw_MD` the encoded parameters of the two hash functions;
2. `Carry.onFirst A n` runs `A` on `encodeTuple [pw_MD, Λ]` **while carrying `Λ` along** (the
   "tee": the rest of the input after the first frame is kept aside, so no separate copy machine is
   needed) and outputs `encodeTuple [out, Λ]`, `out ← A`;
3. `Q` reads `encodeTuple [out, Λ]`.

**The interface of the post-processing** (`PostSpec q k implh f Q`): for every `Λ` the generator
may output and every word `out`, `Q.run (encodeTuple [out, Λ]) = PMF.pure (post q (f Λ) out)`.
(Building such a `Q` from the machine of `implh` with an explicit cost needs a loop over at most
`numBlocks L` compression calls per message; `Def_Foundations_Iterate` provides the unrolled loop.)

**Bounds.** Every `Λ` in the support of the generator has at most `T = setupTime implh` bits
(`length_le_of_mem_setup`: a machine writes at most one output bit per step), so the input of
`prepM` has at most `prepBound q k T` bits and that of `onFirst` at most `carryBound q secBits T`.

## Main results

* **`isReduction_wrapper`**: if `PostSpec q k implh f Q`, then `wrapper … Q A` is a wrapper
  (`IsReduction`) around `A`, for every `A`;
* **`cost_wrapper_le`**: `cost (wrapper … Q A) ≤ wrapFactor … Q * cost A`, with the explicit
  factor `wrapFactor = Carry.carryFactor prepM Q n
  = 250000000000 · cost prepM · cost Q · (4 n + 15921400)`, where `prepM` is a fixed tape-program
  machine depending only on `q, k, λ` and `T`, and `n = carryBound q λ T`;
* `post_eq_nil_of_long`, `exists_postSpec`: `PostSpec` is satisfiable (a table machine over the
  finitely many inputs that matter; its cost is not explicit, so it only rules out vacuity and
  gives the existential `reduction_exists`).
-/

namespace Foundations.MerkleDamgard

open SigabaNeo SigabaNeo.Tape Cslib Turing

/-! ### The bound on the system parameter -/

/-- The clock of the generator of the compression implementation. -/
def setupTime (implh : Impl CRHash.sig) : ℕ := (implh.machine CRHash.Alg.setup).time

theorem length_getD_decodeTuple_one (w : List Bool) :
    ((decodeTuple 1 w).getD 0 []).length ≤ w.length := by
  unfold decodeTuple
  split_ifs with h
  · obtain ⟨hl, he⟩ := Classical.choose_spec h
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
    rw [ha] at he ⊢
    rw [← he, Prog.encodeTuple_single, Prog.length_frame]
    simp only [List.getD_cons_zero]
    omega
  · simp

theorem length_le_time_of_mem_run (M : Machine) (x w : List Bool) (hw : w ∈ (M.run x).support) :
    w.length ≤ M.time := by
  rw [Machine.run_eq_law, PMF.mem_support_map_iff] at hw
  obtain ⟨c, hc, rfl⟩ := hw
  have := Compose.length_output_of_mem_law M.machine M.time _ c hc
  simpa [MultiTapeMachine.initialConfig] using this

theorem crhash_outputs_length (a : CRHash.Alg) : (CRHash.sig a).outputs.length = 1 := by
  unfold CRHash.sig; split_ifs <;> rfl

/-- **Every system parameter has at most `setupTime implh` bits.** -/
theorem length_le_of_mem_setup (p : CRHash.Params) (implh : Impl CRHash.sig) (Λ : List Bool)
    (hΛ : Λ ∈ (CRHash.setup p implh).support) : Λ.length ≤ setupTime implh := by
  simp only [CRHash.setup, out1, Impl.run, PMF.map_comp, PMF.mem_support_map_iff,
    crhash_outputs_length] at hΛ
  obtain ⟨w, hw, rfl⟩ := hΛ
  exact (length_getD_decodeTuple_one w).trans
    (length_le_time_of_mem_run _ _ _ hw)

/-! ### The preparation -/

/-- The frame reader from tape `0` to tape `1` (counter `5`, flag `6`). -/
def wA : Fin 4 ↪ Fin 8 := ⟨![0, 1, 5, 6], by decide⟩
/-- The frame reader from tape `0` to tape `2`. -/
def wL : Fin 4 ↪ Fin 8 := ⟨![0, 2, 5, 6], by decide⟩

/-- **The preparation**: on `encodeTuple [pw, Λ]` (tape `0`), read `pw` (tape `1`) and `Λ`
(tape `2`); write `frame pwMD ++ frame Λ` on tape `3`; write its frame, then the frame of `Λ`, on
tape `4` (stream `7`, counter `5`). -/
def wrapProg (pwMD : List Bool) : XProg 8 :=
  .seq (.frame wA (.prog Prog.unfrP)) <|
  .seq (.frame wL (.prog Prog.unfrP)) <|
  .seq (StreamCipher.snocW 3 (MultiTapeTM.frame pwMD)) <|
  .seq (XProg.frameApP 3 2 7 5) <|
  .seq (XProg.frameApP 4 3 7 5) (XProg.frameApP 4 2 7 5)

theorem wrapProg_wf (pwMD : List Bool) : (wrapProg pwMD).WF :=
  ⟨Prog.wf_unfrP, Prog.wf_unfrP, StreamCipher.wf_snocW _ _,
    XProg.wf_frameApP (by decide) (by decide), XProg.wf_frameApP (by decide) (by decide),
    XProg.wf_frameApP (by decide) (by decide)⟩

theorem wrapProg_coinFree (pwMD : List Bool) : (wrapProg pwMD).CoinFree :=
  XProg.coinFree_seq rfl <| XProg.coinFree_seq rfl <|
    XProg.coinFree_seq (StreamCipher.coinFree_snocW _ _) <| XProg.coinFree_seq rfl <|
      XProg.coinFree_seq rfl rfl

/-- **The law of the preparation.** -/
theorem wrapProg_law (pwMD pw Λ : List Bool) :
    ∃ s, (wrapProg pwMD).law (inputStore 0 (encodeTuple [pw, Λ])) = PMF.pure s ∧
      s 4 = encodeTuple [encodeTuple [pwMD, Λ], Λ] := by
  set s0 := inputStore (0 : Fin 8) (encodeTuple [pw, Λ]) with hs0
  have h1 := StreamCipher.law_frame_unfrP (u := wA) s0 pw (encodeTuple [Λ])
    (by simp [wA, hs0, inputStore, Prog.encodeTuple_cons]) (by simp [wA, hs0, inputStore])
  set s1 := Function.update (Function.update (Function.update s0 (wA 0) (encodeTuple [Λ]))
    (wA 1) (s0 (wA 1) ++ pw)) (wA 2) [] with hs1
  have h2 := StreamCipher.law_frame_unfrP (u := wL) s1 Λ []
    (by simp [wA, wL, hs1, Prog.encodeTuple_single]) (by simp [wA, wL, hs1, hs0, inputStore])
  set s2 := Function.update (Function.update (Function.update s1 (wL 0) []) (wL 1)
    (s1 (wL 1) ++ Λ)) (wL 2) [] with hs2
  have h3 := StreamCipher.law_snocW (3 : Fin 8) (MultiTapeTM.frame pwMD) s2
  set s3 := Function.update s2 3 (s2 3 ++ MultiTapeTM.frame pwMD) with hs3
  have h4 := XProg.law_frameApP (r := (3 : Fin 8)) (a := 2) (S := 7) (c := 5) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) s3
    (by simp [hs3, hs2, hs1, hs0, wA, wL, inputStore])
    (by simp [hs3, hs2, wL])
  set s4 := Function.update s3 3 (s3 3 ++ MultiTapeTM.frame (s3 2)) with hs4
  have h5 := XProg.law_frameApP (r := (4 : Fin 8)) (a := 3) (S := 7) (c := 5) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) s4
    (by simp [hs4, hs3, hs2, hs1, hs0, wA, wL, inputStore])
    (by simp [hs4, hs3, hs2, wL])
  set s5 := Function.update s4 4 (s4 4 ++ MultiTapeTM.frame (s4 3)) with hs5
  have h6 := XProg.law_frameApP (r := (4 : Fin 8)) (a := 2) (S := 7) (c := 5) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) s5
    (by simp [hs5, hs4, hs3, hs2, hs1, hs0, wA, wL, inputStore])
    (by simp [hs5, hs4, hs3, hs2, wL])
  refine ⟨Function.update s5 4 (s5 4 ++ MultiTapeTM.frame (s5 2)), ?_, ?_⟩
  · rw [wrapProg, StreamCipher.law_seq_pure h1, StreamCipher.law_seq_pure h2,
      StreamCipher.law_seq_pure h3, StreamCipher.law_seq_pure h4, StreamCipher.law_seq_pure h5, h6]
  · simp [hs5, hs4, hs3, hs2, hs1, hs0, wA, wL, inputStore, Prog.encodeTuple_cons,
      Prog.encodeTuple_nil]

/-! ### The machines -/

section Machines

variable (q : Params) (k secBits : ℕ)

/-- The encoded parameters of the compression function. -/
def hPw : List Bool := CRHash.paramsWord (hParams q k)

/-- The encoded parameters of the Merkle–Damgård function. -/
def mdPw : List Bool := CRHash.paramsWord (mdParams q secBits)

/-- The bound on the inputs of the preparation, for system parameters of at most `T` bits. -/
def prepBound (T : ℕ) : ℕ := 2 * (hPw q k).length + 2 * T + 2

/-- The bound on the inputs of `onFirst`, for system parameters of at most `T` bits. -/
def carryBound (T : ℕ) : ℕ := 2 * (2 * (mdPw q secBits).length + 2 * T + 2) + 2 * T + 2

/-- The machine of the preparation. -/
noncomputable def prepM (T : ℕ) : Machine :=
  (wrapProg (mdPw q secBits)).toMachineT 0 4 (prepBound q k T)

theorem prepM_run (T : ℕ) (Λ : List Bool) (hΛ : Λ.length ≤ T) :
    (prepM q k secBits T).run (encodeTuple [hPw q k, Λ]) =
      PMF.pure (encodeTuple [encodeTuple [mdPw q secBits, Λ], Λ]) := by
  obtain ⟨s, hs, h4⟩ := wrapProg_law (mdPw q secBits) (hPw q k) Λ
  rw [prepM, XProg.run_toMachineT _ (wrapProg_wf _) _ _ _ _
    (by rw [StreamCipher.length_encodeTuple_two, prepBound]; omega), hs, PMF.pure_map, h4]

theorem deterministic_prepM (T : ℕ) : (prepM q k secBits T).Deterministic :=
  XProg.deterministic_toMachineT _ (wrapProg_coinFree _) _ _ _

/-- **The interface of the post-processing**: on `encodeTuple [out, Λ]`, for every system
parameter `Λ` the generator may output, `Q` outputs `post q (f Λ) out`. -/
def PostSpec (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool) (Q : Machine) :
    Prop :=
  ∀ Λ ∈ (CRHash.setup (hParams q k) implh).support, ∀ out : List Bool,
    Q.run (encodeTuple [out, Λ]) = PMF.pure (post q (f Λ) out)

/-- **The wrapper `B` of Theorem 8.3** around `A`, with the post-processing `Q`. -/
noncomputable def wrapper (implh : Impl CRHash.sig) (Q A : Machine) : Machine :=
  Carry.carry (prepM q k secBits (setupTime implh)) A Q (carryBound q secBits (setupTime implh))

/-- The explicit cost factor of the wrapper. -/
noncomputable def wrapFactor (implh : Impl CRHash.sig) (Q : Machine) : ℕ :=
  Carry.carryFactor (prepM q k secBits (setupTime implh)) Q (carryBound q secBits (setupTime implh))

/-- **The wrapper is a reduction** (`IsReduction`) around every `A`. -/
theorem isReduction_wrapper (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (Q : Machine) (hQ : PostSpec q k implh f Q) (A : Machine) :
    IsReduction q k secBits implh f A (wrapper q k secBits implh Q A) := by
  intro Λ hΛ
  have hT := length_le_of_mem_setup _ implh Λ hΛ
  have e0 : CRHash.paramsWord (hParams q k) = hPw q k := rfl
  rw [e0, wrapper, Carry.run_carry_tuple _ _ _ _ _ _ [Λ]
    (prepM_run q k secBits _ Λ hT)
    (by rw [StreamCipher.length_encodeTuple_two, StreamCipher.length_encodeTuple_two,
      carryBound]; omega)]
  have e : mdPw q secBits = CRHash.paramsWord (mdParams q secBits) := rfl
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

/-- `post` rejects every output longer than `4 L + 2` bits (a pair of messages of at most `L`
bits is encoded in at most that many). -/
theorem post_eq_nil_of_long (q : Params) (g : List Bool → List Bool) (out : List Bool)
    (h : 4 * q.maxLen + 2 < out.length) : post q g out = [] := by
  unfold post
  split
  · next M M' hd =>
    unfold decodeArgs at hd
    split_ifs at hd with hex
    obtain ⟨_, he⟩ := Classical.choose_spec hex
    rw [Option.some.injEq] at hd
    rw [hd] at he
    rw [ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    rw [← he, StreamCipher.length_encodeTuple_two] at h
    omega
  · rfl

/-- **A post-processing machine exists** (a table over the finitely many inputs that matter: the
pairs `(out, Λ)` with `|Λ| ≤ setupTime implh` and `|out| ≤ 4 L + 2`). Its cost is not explicit;
this only shows that `PostSpec` is satisfiable. -/
theorem exists_postSpec (q : Params) (k : ℕ) (implh : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool) :
    ∃ Q : Machine, Q.Deterministic ∧ PostSpec q k implh f Q := by
  classical
  let T := setupTime implh
  let g : List Bool → List Bool := fun y =>
    if h : ∃ p : List Bool × List Bool, y = encodeTuple [p.1, p.2] ∧ p.2.length ≤ T ∧
        p.1.length ≤ 4 * q.maxLen + 2 then
      post q (f h.choose.2) h.choose.1 else []
  have hfin : ∃ b, {y | g y ≠ b}.Finite := by
    refine ⟨[], (List.finite_length_le Bool (2 * (4 * q.maxLen + 2) + 2 * T + 2)).subset ?_⟩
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
  have hT : Λ.length ≤ T := length_le_of_mem_setup _ implh Λ hΛ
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
  · by_cases hl : out.length ≤ 4 * q.maxLen + 2
    · exact absurd ⟨(out, Λ), rfl, hT, hl⟩ h
    · exact (post_eq_nil_of_long q _ out (by omega)).symm

end Foundations.MerkleDamgard
