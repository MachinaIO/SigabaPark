import Definitions.Def_Foundations_MerkleTree_PostLoop
import Definitions.Def_Foundations_MerkleTree_LoopCost
import Definitions.Def_Foundations_MerkleDamgard_WrapCost

/-!
# The cost of the explicit post-processing of Theorem 8.8 and of its wrapper

`Def_Foundations_MerkleTree_PostLoop` builds the post-processing
`postQL q k implh = onFirst decM1 ; rdM1 ; loopQ Mh T ; fin2M` over the hash machine `Mh` of
`implh` (`T` the clock of its generator). With `c = CRHash.cost implh`:

* `cost_loopQ_le`: the loop machine of the two climbs costs at most `C · c^10`
  (`MTL.cost_loopM_le`, its bounds `NR, NQ, N` being linear in `c`);
* **`cost_postQL_le`**: `cost (postQL q k implh) ≤ C · c^13` (`onFirst` linear in its input bound
  times the constant table `decM1`, the reorder quadratic, the loop, the constant table `fin2M`,
  three linear compositions);
* `cost_prepM_le`: the preparation `prepM` of the wrapper (`Def_Foundations_MerkleTree_Wrapper`,
  the compiled `MerkleDamgard.wrapProg` with the ADS parameter word) costs at most `C · c²`;
* **`wrapFactor_le`**: `wrapFactor q k λ implh (postQL q k implh) ≤ W · c^16`, `W` depending only
  on `q, k, λ` (as `MerkleDamgard.MDQ.wrapFactor_le`).

All constants depend only on the parameters `q`, `k` (and `λ`), never on `implh`.
-/

set_option linter.unusedSectionVars false

namespace Foundations.MerkleTree.MTQ

open SigabaNeo SigabaNeo.Tape Foundations.MerkleDamgard.MDL Foundations.MerkleTree.MTL
  Foundations.Glue

variable (q : Params) (k secBits : ℕ)

/-- **The loop machine of the two climbs costs at most `C · c^10`.** -/
theorem cost_loopQ_le : ∃ C : ℕ, ∀ (Mh : Machine) (T c : ℕ), 1 ≤ c → Mh.cost ≤ c → T ≤ c →
    (loopQ q k Mh T).cost ≤ C * c ^ 10 := by
  set κ := stBQ q k + tabB q + 16
  obtain ⟨C, hC⟩ := cost_loopM_le (hPw q k) κ (nOps q + 1)
  refine ⟨C, fun Mh T c hc1 hMc hTc => ?_⟩
  have hH : Mh.time ≤ c := (MLoop.time_le_cost Mh).trans hMc
  have hkk : κ * (c + 1) = κ * c + κ := by ring
  have hk16 : 16 * c ≤ κ * c := Nat.mul_le_mul_right _ (by simp only [κ]; omega)
  exact hC Mh c _ _ _ hMc
    (by unfold nRB xB; simp only [κ] at hkk hk16 ⊢; omega)
    (by unfold nQB; simp only [κ] at hkk hk16 ⊢; omega)
    (by unfold xB; simp only [κ] at hkk hk16 ⊢; omega)

/-- **The explicit post-processing costs at most `C · c^13`**, `c = CRHash.cost implh`. -/
theorem cost_postQL_le : ∃ C : ℕ, ∀ implh : Impl CRHash.sig,
    (postQL q k implh).cost ≤ C * CRHash.cost implh ^ 13 := by
  obtain ⟨CH, hCH⟩ := cost_loopQ_le q k
  obtain ⟨A, B, hR⟩ := p2_rd1
  set κ := rdB1 q 0 + 4
  set R1 := (A + 2 * B + 4) * κ ^ 2 + (XProg.toMachineT rd1 0 9 0).descLen
  set F1 := 8 * outBound q + 15921416
  set D2 := (fin2M q).cost
  refine ⟨500000 * (F1 * (decM1 q).cost) * (500000 * (4 * R1) * (500000 * CH * D2)),
    fun implh => ?_⟩
  set S := implh.machine CRHash.Alg.setup
  set Mh := implh.machine CRHash.Alg.hash
  set c := CRHash.cost implh
  set T := MerkleDamgard.setupTime implh
  have hc : c = S.time + Mh.time + (S.descLen + Mh.descLen) := rfl
  have hT : T = S.time := rfl
  have hc1 : 1 ≤ c := le_trans Mh.one_le_cost (by unfold Machine.cost; omega)
  have hMc : Mh.cost ≤ c := by unfold Machine.cost; omega
  have hTc : T ≤ c := by omega
  -- the decoding stage
  have h1 : (Carry.onFirst (decM1 q) (n1B q T)).cost ≤ F1 * (decM1 q).cost * c := by
    have h := Carry.cost_onFirst_le (decM1 q) (n1B q T)
    have e : Carry.onFirstFactor (n1B q T) ≤ F1 * c := by
      unfold Carry.onFirstFactor n1B
      have : (8 * outBound q + 15921408) ≤ (8 * outBound q + 15921408) * c :=
        Nat.le_mul_of_pos_right _ hc1
      simp only [F1]
      nlinarith
    calc _ ≤ Carry.onFirstFactor (n1B q T) * (decM1 q).cost := h
      _ ≤ F1 * c * (decM1 q).cost := Nat.mul_le_mul_right _ e
      _ = _ := by ring
  -- the reorder
  have h2 : (rdM1 q T).cost ≤ 4 * R1 * c ^ 2 := by
    have h := MerkleDamgard.MDQ.cost_toMachineT_le hR 0 9 (rdB1 q T) κ c (by
      have e : κ * (c + 1) = κ * c + κ := by ring
      have : 4 * c ≤ κ * c := Nat.mul_le_mul_right _ (by simp only [κ]; omega)
      simp only [κ, rdB1] at e this ⊢; omega)
    have e : (c + 1) ^ 2 ≤ 4 * c ^ 2 := by nlinarith
    calc (rdM1 q T).cost ≤ R1 * (c + 1) ^ 2 := h
      _ ≤ R1 * (4 * c ^ 2) := Nat.mul_le_mul_left _ e
      _ = _ := by ring
  have h3 := hCH Mh T c hc1 hMc hTc
  have h4 := Machine.cost_andThenLin_le_mul (loopQ q k Mh T) (fin2M q)
  have h5 := Machine.cost_andThenLin_le_mul (rdM1 q T) ((loopQ q k Mh T).andThenLin (fin2M q))
  have h6 := Machine.cost_andThenLin_le_mul (Carry.onFirst (decM1 q) (n1B q T))
    ((rdM1 q T).andThenLin ((loopQ q k Mh T).andThenLin (fin2M q)))
  have h7 : ((loopQ q k Mh T).andThenLin (fin2M q)).cost ≤ 500000 * CH * D2 * c ^ 10 := by
    calc _ ≤ 500000 * (loopQ q k Mh T).cost * (fin2M q).cost := h4
      _ ≤ 500000 * (CH * c ^ 10) * D2 := by gcongr
      _ = _ := by ring
  have h8 : ((rdM1 q T).andThenLin ((loopQ q k Mh T).andThenLin (fin2M q))).cost ≤
      500000 * (4 * R1) * (500000 * CH * D2) * c ^ 12 := by
    calc _ ≤ 500000 * (rdM1 q T).cost * ((loopQ q k Mh T).andThenLin (fin2M q)).cost := h5
      _ ≤ 500000 * (4 * R1 * c ^ 2) * (500000 * CH * D2 * c ^ 10) := by gcongr
      _ = _ := by ring
  show (postML q k Mh T).cost ≤ _
  calc (postML q k Mh T).cost ≤ 500000 * (Carry.onFirst (decM1 q) (n1B q T)).cost *
        ((rdM1 q T).andThenLin ((loopQ q k Mh T).andThenLin (fin2M q))).cost := h6
    _ ≤ 500000 * (F1 * (decM1 q).cost * c) *
        (500000 * (4 * R1) * (500000 * CH * D2) * c ^ 12) := by gcongr
    _ = _ := by ring

theorem prepBound_eq (T : ℕ) : prepBound q k T = prepBound q k 0 + 2 * T := by
  unfold prepBound; ring

theorem carryBound_eq (T : ℕ) : carryBound q secBits T = carryBound q secBits 0 + 6 * T := by
  unfold carryBound; ring

/-- **The preparation costs at most `C · c²`** for system parameters of at most `c` bits. -/
theorem cost_prepM_le : ∃ C : ℕ, ∀ T c : ℕ, 1 ≤ c → T ≤ c →
    (prepM q k secBits T).cost ≤ C * c ^ 2 := by
  obtain ⟨A, B, h⟩ := MerkleDamgard.MDQ.p2_wrapProg (adsPw q secBits)
  set κ := prepBound q k 0 + 4
  refine ⟨4 * ((A + 2 * B + 4) * κ ^ 2 +
    (XProg.toMachineT (MerkleDamgard.wrapProg (adsPw q secBits)) 0 4 0).descLen),
    fun T c hc1 hTc => ?_⟩
  have hc := MerkleDamgard.MDQ.cost_toMachineT_le h 0 4 (prepBound q k T) κ c (by
    have := prepBound_eq q k T
    have e : κ * (c + 1) = κ * c + κ := by ring
    have : 4 * c ≤ κ * c := Nat.mul_le_mul_right _ (by simp only [κ]; omega)
    simp only [κ] at e this ⊢; omega)
  have e : (c + 1) ^ 2 ≤ 4 * c ^ 2 := by nlinarith
  calc (prepM q k secBits T).cost ≤ _ := hc
    _ ≤ _ * (4 * c ^ 2) := Nat.mul_le_mul_left _ e
    _ = _ := by ring

/-- **The cost factor of the wrapper around the explicit post-processing is at most
`W · c^16`**, `c = CRHash.cost implh`, `W` depending only on `q, k, λ`. -/
theorem wrapFactor_le : ∃ W : ℕ, ∀ implh : Impl CRHash.sig,
    wrapFactor q k secBits implh (postQL q k implh) ≤ W * CRHash.cost implh ^ 16 := by
  obtain ⟨CP, hCP⟩ := cost_prepM_le q k secBits
  obtain ⟨CQ, hCQ⟩ := cost_postQL_le q k
  set F := 4 * carryBound q secBits 0 + 15921400 + 24
  refine ⟨250000000000 * CP * CQ * F, fun implh => ?_⟩
  set S := implh.machine CRHash.Alg.setup
  set Mh := implh.machine CRHash.Alg.hash
  set c := CRHash.cost implh
  set T := MerkleDamgard.setupTime implh
  have hc : c = S.time + Mh.time + (S.descLen + Mh.descLen) := rfl
  have hT : T = S.time := rfl
  have hc1 : 1 ≤ c := le_trans Mh.one_le_cost (by unfold Machine.cost; omega)
  have hTc : T ≤ c := by omega
  have h1 := hCP T c hc1 hTc
  have h2 := hCQ implh
  have h3 : Carry.onFirstFactor (carryBound q secBits T) ≤ F * c := by
    unfold Carry.onFirstFactor
    rw [carryBound_eq]
    have : 4 * carryBound q secBits 0 + 15921400 ≤ (4 * carryBound q secBits 0 + 15921400) * c :=
      Nat.le_mul_of_pos_right _ hc1
    simp only [F]
    nlinarith
  unfold wrapFactor Carry.carryFactor
  calc 250000000000 * (prepM q k secBits T).cost * (postQL q k implh).cost *
        Carry.onFirstFactor (carryBound q secBits T)
      ≤ 250000000000 * (CP * c ^ 2) * (CQ * c ^ 13) * (F * c) := by gcongr
    _ = _ := by ring

end Foundations.MerkleTree.MTQ
