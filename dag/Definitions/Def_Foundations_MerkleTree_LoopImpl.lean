import Definitions.Def_Foundations_MerkleTree_LoopHP
import Definitions.Def_Foundations_MerkleTree_PostCost

/-!
# A Merkle tree implementation with explicit machines for `S`, `H` and `P`

Boneh–Shoup (v0.6), Section 8.9.1. `mtLoopImpl q k λ implh impl₀` is the ADS implementation
whose algorithms are

* `S` = the constant parameter rewriting `setMT` (`encodeTuple [pw_ADS] ↦ encodeTuple [pw_h]`, a
  compiled `putW`) followed (`andThenLin`) by the generator of `implh`: the same law of `Λ`;
* `H` = `hM` and `P` = `pM` of `Def_Foundations_MerkleTree_LoopHP` over the hash machine of
  `implh` (one re-entered copy, `2^{d+1} − 1` hash calls of the post-order tree program);
* `V` = the verifier machine of a given implementation `impl₀`.

**Why `V` is taken from `impl₀`.** `IsMT` asks `V(Λ, ·) = verifyB q (f Λ)` on **every** input
`(iw, x, y, π)`, including arbitrarily long ones. A machine with an explicit cost cannot even read
an unbounded input; it would need a length guard (reject inputs longer than the bound of a
well-formed one) as a compiled primitive, which the machine kit used here does not provide. So `V`
is any verifier meeting `IsMT` (e.g. the table machine of the theorem node
`Foundations.MerkleTree.impl_exists`, whose cost is not explicit), and only `S`, `H`, `P` get
explicit costs.

## Main results

* **`isMT_mtLoopImpl`**: if `impl₀` meets `IsMT`, `implh` computes `f` (`CompressesBy`), is well
  defined and `t > 0`, then `mtLoopImpl q k λ implh impl₀` meets `IsMT`;
* **`cost_mtLoopImpl_le`**: with `c = CRHash.cost implh`, `cost S ≤ C · c`,
  `cost H ≤ C · c^12`, `cost P ≤ C · c^12`, `C` depending only on `q, k, λ` (degree `10` from the
  loop machine, `2` from the quadratic preparation, constant tables).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MerkleTree.MTI

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MerkleDamgard.MDL Foundations.MerkleTree.MTS
  Foundations.MerkleTree.MTL Foundations.MerkleTree.MTQ Foundations.Glue

variable (q : Params) (k secBits : ℕ)

/-! ### The implementation -/

/-- **The parameter rewriting** `encodeTuple [pw_ADS] ↦ encodeTuple [pw_h]` (a constant). -/
noncomputable def setMT : Machine :=
  XProg.toMachineT (.prog (Prog.putW (9 : Fin 17) (encodeTuple [hPw q k]))) 0 9
    (encodeTuple [adsPw q secBits]).length

theorem run_setMT :
    (setMT q k secBits).run (encodeTuple [adsPw q secBits]) = PMF.pure (encodeTuple [hPw q k]) := by
  rw [setMT, run_toMachineT_pure (by exact Prog.wf_putW _ _) (by exact Prog.coinFree_putW _ _) _ _
    le_rfl]
  simp [XProg.flat, Prog.run_putW]

theorem deterministic_setMT : (setMT q k secBits).Deterministic :=
  XProg.deterministic_toMachineT _ (by exact Prog.coinFree_putW _ _) _ _ _

/-- **The Merkle tree implementation with explicit `S`, `H`, `P`** over `implh`, with the verifier
of `impl₀`. -/
noncomputable def mtLoopImpl (implh : Impl CRHash.sig) (impl0 : Impl ADS.sig) : Impl ADS.sig where
  machine a :=
    if a = ADS.Alg.setup then (setMT q k secBits).andThenLin (implh.machine CRHash.Alg.setup)
    else if a = ADS.Alg.hash then
      hM q k secBits (implh.machine CRHash.Alg.hash) (MerkleDamgard.setupTime implh)
    else if a = ADS.Alg.prove then
      pM q k secBits (implh.machine CRHash.Alg.hash) (MerkleDamgard.setupTime implh)
    else impl0.machine ADS.Alg.verify
  deterministic a ha := by
    by_cases h0 : a = ADS.Alg.setup
    · subst h0; exact absurd ha (by decide)
    · simp only [h0, ite_false]
      split_ifs
      · exact deterministic_hM q k secBits _ (implh.deterministic CRHash.Alg.hash rfl) _
      · exact deterministic_pM q k secBits _ (implh.deterministic CRHash.Alg.hash rfl) _
      · exact impl0.deterministic ADS.Alg.verify rfl

section Machines

variable (implh : Impl CRHash.sig) (impl0 : Impl ADS.sig)

theorem mt_setup : (mtLoopImpl q k secBits implh impl0).machine ADS.Alg.setup =
    (setMT q k secBits).andThenLin (implh.machine CRHash.Alg.setup) := by simp [mtLoopImpl]

theorem mt_hash : (mtLoopImpl q k secBits implh impl0).machine ADS.Alg.hash =
    hM q k secBits (implh.machine CRHash.Alg.hash) (MerkleDamgard.setupTime implh) := by
  simp [mtLoopImpl, ADS.Alg.hash, ADS.Alg.setup]

theorem mt_prove : (mtLoopImpl q k secBits implh impl0).machine ADS.Alg.prove =
    pM q k secBits (implh.machine CRHash.Alg.hash) (MerkleDamgard.setupTime implh) := by
  simp [mtLoopImpl, ADS.Alg.hash, ADS.Alg.setup, ADS.Alg.prove]

theorem mt_verify : (mtLoopImpl q k secBits implh impl0).machine ADS.Alg.verify =
    impl0.machine ADS.Alg.verify := by
  simp [mtLoopImpl, ADS.Alg.hash, ADS.Alg.setup, ADS.Alg.prove, ADS.Alg.verify]

end Machines

theorem ads_outputs_length (a : ADS.Alg) : (ADS.sig a).outputs.length = 1 := by
  unfold ADS.sig; split_ifs <;> rfl

theorem decode_one (w : List Bool) : decodeTuple 1 (encodeTuple [w]) = [w] := by
  have h := decodeTuple_encodeTuple [w]
  simpa using h

/-- **The implementation is a Merkle tree implementation.** -/
theorem isMT_mtLoopImpl (ht : 0 < q.digestLen) (implh : Impl CRHash.sig) (impl0 : Impl ADS.sig)
    (f : List Bool → List Bool → List Bool) (hmt : IsMT q k secBits implh impl0 f)
    (hwd : CRHash.WellDefined (hParams q k) implh) :
    IsMT q k secBits implh (mtLoopImpl q k secBits implh impl0) f := by
  have hc := hmt.1
  refine ⟨hc, ?_, ?_, ?_⟩
  · simp only [ADS.setup, CRHash.setup, out1, Impl.run]
    rw [mt_setup, Machine.run_andThenLin,
      show ADS.paramsWord (adsParams q secBits) = adsPw q secBits from rfl, run_setMT,
      PMF.pure_bind]
    rfl
  · intro Λ hΛ T hT
    have hl := MerkleDamgard.length_le_of_mem_setup _ implh Λ hΛ
    have hF := hF_of q k ht implh f hc hwd Λ hΛ
    have hFl : ∀ z, okL q.itemLen q.digestLen z = true → (f Λ z).length = q.digestLen :=
      fun z hz => length_f_of_wd q k implh f hc hwd Λ hΛ z (by simpa [okL] using hz)
    have hTl : T.length = 2 ^ q.depth := by simpa [adsParams] using hT.1
    have hTx : ∀ x ∈ T, x.length = q.itemLen := fun x hx => by
      simpa [ADS.IsItem, adsParams] using hT.2 x hx
    refine ⟨?_, ?_⟩
    · simp only [ADS.hash, out1, Impl.run]
      rw [mt_hash, ads_outputs_length,
        show encodeTuple (ADS.paramsWord (adsParams q secBits) :: [Λ, encodeTuple T]) =
          encodeTuple [adsPw q secBits, Λ, encodeTuple T] from rfl,
        run_hM q k secBits _ (f Λ) Λ _ hF hFl hl T hTl hTx, PMF.pure_map, PMF.pure_map,
        decode_one]
      rfl
    · intro i hi1 hi2
      have hx : (T.getD (i - 1) []).length ≤ q.itemLen := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact le_of_eq (hTx _ (List.getElem_mem _))
      simp only [ADS.prove, out1, Impl.run]
      rw [mt_prove, ads_outputs_length,
        show encodeTuple (ADS.paramsWord (adsParams q secBits) ::
            [Λ, unary i, T.getD (i - 1) [], encodeTuple T]) =
          encodeTuple [adsPw q secBits, Λ, unary i, T.getD (i - 1) [], encodeTuple T] from rfl,
        run_pM q k secBits _ (f Λ) Λ _ hF hFl hl T hTl hTx i hi1 hi2 _ hx, PMF.pure_map,
        PMF.pure_map, decode_one]
      rfl
  · intro Λ hΛ iw x y π
    rw [← hmt.2.2.2 Λ hΛ iw x y π]
    simp only [ADS.verify, out1, Impl.run]
    rw [mt_verify]

/-! ### The costs -/

theorem xBI_eq (X T : ℕ) : xBI q X T = xBI q X 0 + 4 * T := by unfold xBI; ring

/-- **The loop machine of the tree program costs at most `C · c^10`.** -/
theorem cost_loopI_le (X : ℕ) : ∃ C : ℕ, ∀ (Mh : Machine) (T c : ℕ), Mh.cost ≤ c → T ≤ c →
    (loopI q k Mh T X).cost ≤ C * c ^ 10 := by
  set κ := stBI q k X + xBI q X 0 + 16
  obtain ⟨C, hC⟩ := cost_loopM_le (hPw q k) κ (nT q + 1)
  refine ⟨C, fun Mh T c hMc hTc => ?_⟩
  have hH : Mh.time ≤ c := (MLoop.time_le_cost Mh).trans hMc
  have hkk : κ * (c + 1) = κ * c + κ := by ring
  have hk16 : 16 * c ≤ κ * c := Nat.mul_le_mul_right _ (by simp only [κ]; omega)
  have hx := xBI_eq q X T
  exact hC Mh c _ _ _ hMc
    (by simp only [κ] at hkk hk16 ⊢; omega)
    (by simp only [κ] at hkk hk16 ⊢; omega)
    (by simp only [κ] at hkk hk16 ⊢; omega)

theorem nPH_eq (T : ℕ) : nPH q secBits T = nPH q secBits 0 + 2 * T := by unfold nPH; ring

theorem nPP_eq (T : ℕ) : nPP q secBits T = nPP q secBits 0 + 2 * T := by unfold nPP; ring

/-- A compiled program with a quadratic clock on inputs of at most `n₀ + 2T` bits costs at most
`C · c²` for `1 ≤ c`, `T ≤ c`. -/
theorem cost_prep_le {p : XProg 17} {A B : ℕ} (h : P2 p A B) (n0 : ℕ) : ∃ C : ℕ, ∀ T c : ℕ,
    1 ≤ c → T ≤ c → (XProg.toMachineT p 0 9 (n0 + 2 * T)).cost ≤ C * c ^ 2 := by
  set κ := n0 + 4
  refine ⟨4 * ((A + 2 * B + 4) * κ ^ 2 + (XProg.toMachineT p 0 9 0).descLen),
    fun T c hc1 hTc => ?_⟩
  have hc := MerkleDamgard.MDQ.cost_toMachineT_le h 0 9 (n0 + 2 * T) κ c (by
    have e : κ * (c + 1) = κ * c + κ := by ring
    have : 4 * c ≤ κ * c := Nat.mul_le_mul_right _ (by simp only [κ]; omega)
    simp only [κ] at e this ⊢; omega)
  have e : (c + 1) ^ 2 ≤ 4 * c ^ 2 := by nlinarith
  calc _ ≤ _ := hc
    _ ≤ _ * (4 * c ^ 2) := Nat.mul_le_mul_left _ e
    _ = _ := by ring

/-- **`H` costs at most `C · c^12`.** -/
theorem cost_hM_le : ∃ C : ℕ, ∀ (Mh : Machine) (T c : ℕ), 1 ≤ c → Mh.cost ≤ c → T ≤ c →
    (hM q k secBits Mh T).cost ≤ C * c ^ 12 := by
  obtain ⟨A, B, hp⟩ := p2_progH (Wd q)
  obtain ⟨CP, hCP⟩ := cost_prep_le hp (nPH q secBits 0)
  obtain ⟨CL, hCL⟩ := cost_loopI_le q k 0
  set D := (finHM q).cost
  refine ⟨500000 * CP * (500000 * CL * D), fun Mh T c hc1 hMc hTc => ?_⟩
  have h1 : (prepHM q secBits T).cost ≤ CP * c ^ 2 := by
    rw [prepHM, nPH_eq]; exact hCP T c hc1 hTc
  have h2 := hCL Mh T c hMc hTc
  have h3 := Machine.cost_andThenLin_le_mul (loopI q k Mh T 0) (finHM q)
  have h4 := Machine.cost_andThenLin_le_mul (prepHM q secBits T)
    ((loopI q k Mh T 0).andThenLin (finHM q))
  calc (hM q k secBits Mh T).cost
      ≤ 500000 * (prepHM q secBits T).cost * ((loopI q k Mh T 0).andThenLin (finHM q)).cost := h4
    _ ≤ 500000 * (CP * c ^ 2) * (500000 * (CL * c ^ 10) * D) := by
        gcongr; exact h3.trans (by gcongr)
    _ = _ := by ring

/-- **`P` costs at most `C · c^12`.** -/
theorem cost_pM_le : ∃ C : ℕ, ∀ (Mh : Machine) (T c : ℕ), 1 ≤ c → Mh.cost ≤ c → T ≤ c →
    (pM q k secBits Mh T).cost ≤ C * c ^ 12 := by
  obtain ⟨A, B, hp⟩ := p2_progP (Wd q)
  obtain ⟨CP, hCP⟩ := cost_prep_le hp (nPP q secBits 0)
  obtain ⟨CL, hCL⟩ := cost_loopI_le q k (2 ^ q.depth)
  set D := (finPM q).cost
  refine ⟨500000 * CP * (500000 * CL * D), fun Mh T c hc1 hMc hTc => ?_⟩
  have h1 : (prepPM q secBits T).cost ≤ CP * c ^ 2 := by
    rw [prepPM, nPP_eq]; exact hCP T c hc1 hTc
  have h2 := hCL Mh T c hMc hTc
  have h3 := Machine.cost_andThenLin_le_mul (loopI q k Mh T (2 ^ q.depth)) (finPM q)
  have h4 := Machine.cost_andThenLin_le_mul (prepPM q secBits T)
    ((loopI q k Mh T (2 ^ q.depth)).andThenLin (finPM q))
  calc (pM q k secBits Mh T).cost
      ≤ 500000 * (prepPM q secBits T).cost *
          ((loopI q k Mh T (2 ^ q.depth)).andThenLin (finPM q)).cost := h4
    _ ≤ 500000 * (CP * c ^ 2) * (500000 * (CL * c ^ 10) * D) := by
        gcongr; exact h3.trans (by gcongr)
    _ = _ := by ring

/-- **The costs of `S`, `H`, `P`**: at most `C · c`, `C · c^12`, `C · c^12`,
`c = CRHash.cost implh`, `C` depending only on `q, k, λ`. -/
theorem cost_mtLoopImpl_le : ∃ C : ℕ, ∀ (implh : Impl CRHash.sig) (impl0 : Impl ADS.sig),
    ((mtLoopImpl q k secBits implh impl0).machine ADS.Alg.setup).cost ≤ C * CRHash.cost implh ∧
    ((mtLoopImpl q k secBits implh impl0).machine ADS.Alg.hash).cost ≤
      C * CRHash.cost implh ^ 12 ∧
    ((mtLoopImpl q k secBits implh impl0).machine ADS.Alg.prove).cost ≤
      C * CRHash.cost implh ^ 12 := by
  obtain ⟨CH, hCH⟩ := cost_hM_le q k secBits
  obtain ⟨CP, hCP⟩ := cost_pM_le q k secBits
  refine ⟨500000 * (setMT q k secBits).cost + CH + CP, fun implh impl0 => ?_⟩
  set S := implh.machine CRHash.Alg.setup
  set Mh := implh.machine CRHash.Alg.hash
  set c := CRHash.cost implh
  set T := MerkleDamgard.setupTime implh
  have hc : c = S.time + Mh.time + (S.descLen + Mh.descLen) := rfl
  have hT : T = S.time := rfl
  have hc1 : 1 ≤ c := le_trans Mh.one_le_cost (by unfold Machine.cost; omega)
  have hMc : Mh.cost ≤ c := by unfold Machine.cost; omega
  have hSc : S.cost ≤ c := by unfold Machine.cost; omega
  have hTc : T ≤ c := by omega
  have hc12 : 1 ≤ c ^ 12 := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [mt_setup]
    calc ((setMT q k secBits).andThenLin S).cost ≤ 500000 * (setMT q k secBits).cost * S.cost :=
          Machine.cost_andThenLin_le_mul _ _
      _ ≤ 500000 * (setMT q k secBits).cost * c := Nat.mul_le_mul_left _ hSc
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · rw [mt_hash]
    calc _ ≤ CH * c ^ 12 := hCH Mh T c hc1 hMc hTc
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · rw [mt_prove]
    calc _ ≤ CP * c ^ 12 := hCP Mh T c hc1 hMc hTc
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Foundations.MerkleTree.MTI
