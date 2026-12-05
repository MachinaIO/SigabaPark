import Definitions.Def_Foundations_MerkleDamgard_QLoop
import Definitions.Def_Foundations_MerkleDamgard_WrapperT

/-!
# An explicit post-processing machine for the wrapper of Theorem 8.3

Boneh–Shoup (v0.6), Theorem 8.3 (p. 297). `Def_Foundations_MerkleDamgard_WrapperT` reduces the
collision resistance of Merkle–Damgård to a post-processing machine `Q` meeting the bounded
interface `PostSpecB`: on `encodeTuple [out, Λ]` with `|out| ≤ 4L + 2`, `Q` outputs
`post q (f Λ) out` (decode `(M, M')`, run the backward scan `extract`). This file builds such a
`Q` explicitly over the hash machine `Mh` of the compression implementation:

  `postM Mh T = onFirst decM ; rdM ; hashQ Mh T`

1. `decM = fixM (4L+2) decT []` under `Carry.onFirst` (the system parameter is carried along): a
   fixed table on the at most `4L + 2` bits of `out`, mapping it to `encodeTuple [pad M, pad M']`
   if `out = encodeTuple [M, M']` with `|M|, |M'| ≤ L`, and to `encodeTuple [[], []]` otherwise;
2. `rdM` (the compiled `rdProg`): `frame (encodeTuple [P, P']) ++ frame Λ ↦
   encodeTuple [Λ, Λ, P, P']`;
3. `hashQ` (`Def_Foundations_MerkleDamgard_QLoop`): the loop machine re-entering `Mh` for both
   chains, then the backward scan.

## Main results

* `run_postM`: the output law, for `|out| ≤ 4L + 2`, `|Λ| ≤ T`, `Mh` computing `F` with `n`-bit
  outputs;
* **`postSpecB_postQ`**: `postQ q k implh = postM (hash machine of implh) (setupTime implh)` meets
  `PostSpecB q k implh f` whenever `implh` computes `f` (`CompressesBy`), is well defined and
  `n > 0`; `deterministic_postQ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MerkleDamgard.MDQ

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MerkleDamgard.MDL Foundations.Glue

variable (q : Params) (k : ℕ)

/-! ### The decoding table -/

/-- The padded messages `(pad M, pad M')` of a valid output, `([], [])` otherwise. -/
noncomputable def decP (out : List Bool) : List Bool × List Bool :=
  match decodeArgs 2 out with
  | some [M, M'] =>
    if M.length ≤ q.maxLen ∧ M'.length ≤ q.maxLen then (pad q M, pad q M') else ([], [])
  | _ => ([], [])

/-- The table: `encodeTuple [pad M, pad M']` or `encodeTuple [[], []]`. -/
noncomputable def decT (out : List Bool) : List Bool := encodeTuple [(decP q out).1, (decP q out).2]

/-- **The decoding machine** (a fixed table on the outputs of at most `4L + 2` bits). -/
noncomputable def decM : Machine := fixM (outBound q) (decT q) []

/-- `post` by cases on the decoding. -/
theorem post_cases (g : List Bool → List Bool) (out : List Bool) :
    (∃ M M', M.length ≤ q.maxLen ∧ M'.length ≤ q.maxLen ∧ decP q out = (pad q M, pad q M') ∧
      post q g out = match extract q g M M' with
        | some (x, y) => encodeTuple [x, y]
        | none => []) ∨
    (decP q out = ([], []) ∧ post q g out = []) := by
  unfold post decP
  rcases decodeArgs 2 out with _ | _ | ⟨M, _ | ⟨M', _ | ⟨_, _⟩⟩⟩
  all_goals try exact Or.inr ⟨rfl, rfl⟩
  by_cases h : M.length ≤ q.maxLen ∧ M'.length ≤ q.maxLen
  · exact Or.inl ⟨M, M', h.1, h.2, by dsimp only; rw [if_pos h], by dsimp only; rw [if_pos h]; rfl⟩
  · exact Or.inr ⟨by dsimp only; rw [if_neg h], by dsimp only; rw [if_neg h]⟩

/-! ### The machines -/

/-- The bound on the inputs of `onFirst decM`. -/
def n1B (T : ℕ) : ℕ := 2 * outBound q + 2 * T + 2

/-- The bound on the inputs of the reorder. -/
def rdB (T : ℕ) : ℕ := 8 * recMax q + 2 * T + 6

/-- The reorder machine. -/
noncomputable def rdM (T : ℕ) : Machine := XProg.toMachineT rdProg 0 9 (rdB q T)

/-- **The explicit post-processing** over the compression machine `Mh`, for system parameters
of at most `T` bits. -/
noncomputable def postM (Mh : Machine) (T : ℕ) : Machine :=
  (Carry.onFirst (decM q) (n1B q T)).andThenLin ((rdM q T).andThenLin (hashQ q k Mh T))

/-- The post-processing of an implementation of the compression function. -/
noncomputable def postQ (implh : Impl CRHash.sig) : Machine :=
  postM q k (implh.machine CRHash.Alg.hash) (setupTime implh)

theorem deterministic_postM (Mh : Machine) (hMh : Mh.Deterministic) (T : ℕ) :
    (postM q k Mh T).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst _ (deterministic_fixM _ _ _) _)
    (Carry.deterministic_andThenLin _ _
      (XProg.deterministic_toMachineT _ coinFree_rdProg _ _ _)
      (deterministic_hashQ q k Mh hMh T))

theorem deterministic_postQ (implh : Impl CRHash.sig) : (postQ q k implh).Deterministic :=
  deterministic_postM q k _ (implh.deterministic CRHash.Alg.hash rfl) _

/-! ### The output law -/

theorem padMax_le_recMax : padMax q ≤ recMax q := by
  unfold recMax
  rcases Nat.eq_zero_or_pos (q.chainLen + q.blockLen) with h | h
  · have : q.blockLen = 0 := by omega
    simp [padMax, this]
  · nlinarith

theorem length_pad_le (hq : q.Valid) (M : List Bool) (hM : M.length ≤ q.maxLen) :
    (pad q M).length ≤ padMax q := by
  rw [length_pad q hq.1, padMax]
  exact Nat.mul_le_mul_right _ (numBlocks_mono q hM)

theorem decP_props (hq : q.Valid) (out : List Bool) :
    q.blockLen ∣ (decP q out).1.length ∧ q.blockLen ∣ (decP q out).2.length ∧
      (decP q out).1.length ≤ padMax q ∧ (decP q out).2.length ≤ padMax q := by
  unfold decP
  split
  · split_ifs with h
    · exact ⟨⟨_, by rw [length_pad q hq.1, Nat.mul_comm]⟩, ⟨_, by rw [length_pad q hq.1, Nat.mul_comm]⟩,
        length_pad_le q hq _ h.1, length_pad_le q hq _ h.2⟩
    · simp
  · simp

theorem good_init (hq : q.Valid) (out : List Bool) :
    Good2 q ⟨(decP q out).1, (decP q out).2, q.iv, [], []⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := decP_props q hq out
  refine ⟨h1, h2, hq.2.2.1, ?_⟩
  simp only [List.length_nil, Nat.add_zero, Nat.mul_zero, Nat.zero_add, recMax]
  have : (decP q out).1.length + (decP q out).2.length ≤ 2 * padMax q := by omega
  calc (q.chainLen + q.blockLen) * ((decP q out).1.length + (decP q out).2.length)
      ≤ (q.chainLen + q.blockLen) * (2 * padMax q) := Nat.mul_le_mul_left _ this
    _ = _ := by ring

section Law

variable (Mh : Machine) (F : List Bool → List Bool) (l : List Bool) (T : ℕ)
  (hq : q.Valid)
  (hF : ∀ x : List Bool, x.length = q.chainLen + q.blockLen →
    ∀ w ∈ (Mh.run (encodeTuple [hPw q k, l, x])).support, w = MultiTapeTM.frame (F x))
  (hFl : ∀ x : List Bool, x.length = q.chainLen + q.blockLen → (F x).length = q.chainLen)
  (hl : l.length ≤ T)

include hq hFl in
theorem good_iter : ∀ (i : ℕ) (σ : QS), Good2 q σ → Good2 q ((gS2 q F)^[i] σ)
  | 0, _, h => h
  | i + 1, σ, h => by
    rw [Function.iterate_succ_apply']; exact good_gS2 q F hFl hq _ (good_iter i σ h)

include hq hFl in
theorem length_inputs_rev (bs : List (List Bool)) (hb : ∀ m ∈ bs, m.length = q.blockLen) :
    ∀ x ∈ (inputs F q.iv bs).reverse, x.length = mB q := by
  intro x hx
  rw [List.mem_reverse] at hx
  exact (chain_props F hFl bs q.iv hq.2.2.1 hb).2.1 x hx

include hq hF hFl hl in
/-- **The loop on the decoded word**: `post`. -/
theorem run_hashQ_post (out : List Bool) :
    (hashQ q k Mh T).run (encodeTuple [l, l, (decP q out).1, (decP q out).2]) =
      PMF.pure (post q F out) := by
  rw [run_hashQ q k Mh F l T hq hF hFl hl _ _ (good_init q hq out)]
  have hnQ : nQ q - 1 = 2 * numBlocks q q.maxLen := by unfold nQ; omega
  rcases post_cases q F out with ⟨M, M', hM, hM', hd, hp⟩ | ⟨hd, hp⟩
  · rw [hd, hp, hnQ]
    simp only
    rw [iter_two q F hq M M' _ (by
      have := numBlocks_mono q hM; have := numBlocks_mono q hM'; omega)]
    have ea : advW2 q (hPw q k) l ⟨[], [], mdHash q F M',
        (inputs F q.iv (blocks q (pad q M'))).reverse.flatten,
        (inputs F q.iv (blocks q (pad q M))).reverse.flatten⟩ =
        stW8 [] l [] [] [false] (mdHash q F M')
          (inputs F q.iv (blocks q (pad q M'))).reverse.flatten
          (inputs F q.iv (blocks q (pad q M))).reverse.flatten := by
      simp [advW2, advA, sw]
    have hb1 := (blocks_pad q hq.1 M).2.1
    have hb2 := (blocks_pad q hq.1 M').2.1
    have hmd := length_mdHash q hq F hFl M'
    obtain ⟨gc, gr⟩ : (inputs F q.iv (blocks q (pad q M'))).reverse.flatten.length ≤ recMax q ∧
        (inputs F q.iv (blocks q (pad q M))).reverse.flatten.length ≤ recMax q := by
      have g := good_init q hq out
      rw [hd] at g
      have g' := good_iter q F hq hFl (2 * numBlocks q q.maxLen) _ g
      rw [iter_two q F hq M M' _ (by
        have := numBlocks_mono q hM; have := numBlocks_mono q hM'; omega)] at g'
      have := good_len q _ g' hq.1
      exact ⟨this.2.2.1, this.2.2.2⟩
    rw [ea, run_scM q k T _ _ _ _ _ _ _ _
      (length_st8_le q k T _ _ _ _ _ _ _ _ (by simp) hl (by simp) (by simp) (by simp) hmd gc gr)]
    congr 1
    have hl1 : (inputs F q.iv (blocks q (pad q M))).reverse.length < fB q := by
      rw [List.length_reverse, length_inputs, (blocks_pad q hq.1 M).2.2, fB]
      have := numBlocks_mono q hM; omega
    rw [scanF_flatten (mB q) (by have := hq.1; unfold mB; omega) _ _ _
      (length_inputs_rev q F hq hFl _ hb1) (length_inputs_rev q F hq hFl _ hb2) hl1]
    rfl
  · rw [hd, hp]
    simp only
    rw [iter_fix]
    have ea : advW2 q (hPw q k) l ⟨[], [], q.iv, [], []⟩ = stW8 [] l [] [] [false] q.iv [] [] := by
      simp [advW2, advA, sw]
    rw [ea, run_scM q k T _ _ _ _ _ _ _ _
      (length_st8_le q k T _ _ _ _ _ _ _ _ (by simp) hl (by simp) (by simp) (by simp) hq.2.2.1
        (by simp) (by simp))]
    rfl

include hq hF hFl hl in
/-- **The output law of the explicit post-processing.** -/
theorem run_postM (out : List Bool) (hout : out.length ≤ outBound q) :
    (postM q k Mh T).run (encodeTuple [out, l]) = PMF.pure (post q F out) := by
  obtain ⟨d1, d2, d3, d4⟩ := decP_props q hq out
  have r3 := padMax_le_recMax q
  rw [postM, Machine.run_andThenLin, Prog.encodeTuple_cons,
    Carry.run_onFirst _ _ _ _ (by
      simp only [List.length_append, Prog.length_frame, MDL.length_encodeTuple, List.map,
        List.sum_cons, List.sum_nil, n1B]; omega),
    decM, run_fixM_of_le _ _ hout, PMF.pure_map, PMF.pure_bind, Machine.run_andThenLin,
    Prog.encodeTuple_single, rdM, run_toMachineT_pure wf_rdProg coinFree_rdProg _ _ (by
      simp only [List.length_append, Prog.length_frame, decT, MDL.length_encodeTuple, List.map,
        List.sum_cons, List.sum_nil, rdB]; omega),
    decT, run_rdProg, PMF.pure_bind]
  exact run_hashQ_post q k Mh F l T hq hF hFl hl out

end Law

/-! ### The interface -/

theorem eq_frame_of_decode' (w y : List Bool) (h : (decodeTuple 1 w).getD 0 [] = y) (hy : y ≠ []) :
    w = MultiTapeTM.frame y := eq_frame_of_decode w y h hy

private theorem prob_pure_len (a : List Bool) (n : ℕ) :
    prob (PMF.pure a) (fun h => h.length = n) = if a.length = n then 1 else 0 := by
  unfold prob
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases ha : a.length = n <;> simp [ha]

/-- A well-defined compression implementation computing `f` has `n`-bit outputs. -/
theorem length_f_of_wd (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (hc : CompressesBy q k implh f) (hwd : CRHash.WellDefined (hParams q k) implh) :
    ∀ Λ ∈ (CRHash.setup (hParams q k) implh).support, ∀ x : List Bool,
      x.length = q.chainLen + q.blockLen → (f Λ x).length = q.chainLen := by
  intro Λ hΛ x hx
  have h := hwd Λ x hΛ (by simp [CRHash.IsMsg, HasLen, hParams, hx])
  rw [hc Λ hΛ x hx, prob_pure_len] at h
  by_contra hne
  rw [ite_eq_right (by simpa [hParams] using hne)] at h
  norm_num at h

/-- The hash machine of a compression implementation computing `f` outputs `frame (f Λ x)`. -/
theorem hF_of (hn : 0 < q.chainLen) (implh : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool) (hc : CompressesBy q k implh f)
    (hwd : CRHash.WellDefined (hParams q k) implh) (Λ : List Bool)
    (hΛ : Λ ∈ (CRHash.setup (hParams q k) implh).support) :
    ∀ x : List Bool, x.length = q.chainLen + q.blockLen →
      ∀ w ∈ ((implh.machine CRHash.Alg.hash).run (encodeTuple [hPw q k, Λ, x])).support,
        w = MultiTapeTM.frame (f Λ x) := by
  intro x hx w hw
  have h := hc Λ hΛ x hx
  simp only [CRHash.hash, out1, Impl.run, PMF.map_comp, crhash_outputs_length] at h
  have hmem : (Function.comp (fun out => out.getD 0 []) (decodeTuple 1)) w ∈
      (PMF.pure (f Λ x)).support := by
    rw [← h]; exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
  rw [PMF.support_pure, Set.mem_singleton_iff] at hmem
  refine eq_frame_of_decode w _ hmem ?_
  intro h0
  have := length_f_of_wd q k implh f hc hwd Λ hΛ x hx
  rw [h0] at this; simp at this; omega

/-- **The explicit post-processing meets the bounded interface.** -/
theorem postSpecB_postQ (hq : q.Valid) (hn : 0 < q.chainLen) (implh : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool) (hc : CompressesBy q k implh f)
    (hwd : CRHash.WellDefined (hParams q k) implh) :
    PostSpecB q k implh f (postQ q k implh) := by
  intro Λ hΛ out hout
  exact run_postM q k _ (f Λ) Λ (setupTime implh) hq (hF_of q k hn implh f hc hwd Λ hΛ)
    (length_f_of_wd q k implh f hc hwd Λ hΛ) (length_le_of_mem_setup _ implh Λ hΛ) out hout

end Foundations.MerkleDamgard.MDQ
