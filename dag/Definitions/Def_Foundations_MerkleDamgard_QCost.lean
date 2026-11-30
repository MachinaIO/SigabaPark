import Definitions.Def_Foundations_MerkleDamgard_QPost
import Definitions.Def_Foundations_MerkleDamgard_LoopCost

/-!
# The cost of the explicit post-processing of Theorem 8.3

`Def_Foundations_MerkleDamgard_QPost` builds the post-processing
`postQ q k implh = onFirst decM ; rdM ; hashQ Mh T` over the hash machine `Mh` of the compression
implementation (`T` the clock of its generator). Here its cost is bounded by a polynomial of fixed
degree in the cost `c = CRHash.cost implh`:

* `cost_toMachineT_le`: a framed program with a quadratic clock (`P2 p A B`) compiled for inputs
  of at most `n ≤ κ (c+1) - 1` bits costs at most `((A + 2B + 4) κ² + descLen₀) (c+1)²`;
* `cost_hashQ_le`: the loop machine of the two chains costs at most `C · c^10` (degree `6` from the
  loop kit, `4` from the quadratic glue on inputs linear in `c`), as for the Merkle–Damgård loop
  (`Def_Foundations_MerkleDamgard_LoopCost`);
* **`cost_postQ_le`**: `cost (postQ q k implh) ≤ C · c^13`, `C` depending only on `q` and `k`
  (`onFirst` linear in its input bound, the reorder quadratic, two linear compositions).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MerkleDamgard.MDQ

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MerkleDamgard.MDL Foundations.Glue

theorem cost_toMachineT_le {k : ℕ} {p : XProg k} {A B : ℕ} (h : P2 p A B) (i o : Fin k)
    (n κ c : ℕ) (hn : n + 1 ≤ κ * (c + 1)) :
    (XProg.toMachineT p i o n).cost ≤
      ((A + 2 * B + 4) * κ ^ 2 + (XProg.toMachineT p i o 0).descLen) * (c + 1) ^ 2 := by
  have ht := time_toMachineT_le h i o n
  have h2 : (n + 1) ^ 2 ≤ κ ^ 2 * (c + 1) ^ 2 := by
    calc (n + 1) ^ 2 ≤ (κ * (c + 1)) ^ 2 := Nat.pow_le_pow_left hn 2
      _ = _ := by ring
  have h3 : 1 ≤ (c + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hd := descLen_toMachineT p i o n
  unfold Machine.cost
  rw [hd]
  have := Nat.mul_le_mul_left (A + 2 * B + 4) h2
  have h4 : (XProg.toMachineT p i o 0).descLen ≤ (XProg.toMachineT p i o 0).descLen * (c + 1) ^ 2 :=
    Nat.le_mul_of_pos_right _ h3
  nlinarith

variable (q : Params) (k : ℕ)

theorem st8B_eq (T : ℕ) : st8B q k T = st8B q k 0 + 6 * T := by unfold st8B uMax; ring

theorem x0B_eq (T : ℕ) : x0B q T = x0B q 0 + 4 * T := by unfold x0B; ring

/-- The linear factor of the input bounds of the loop. -/
def kapQ : ℕ := st8B q k 0 + x0B q 0 + 12

/-- **The loop machine of the two chains costs at most `C · c^10`.** -/
theorem cost_hashQ_le : ∃ C : ℕ, ∀ (Mh : Machine) (T c : ℕ), 1 ≤ c → Mh.cost ≤ c → T ≤ c →
    (hashQ q k Mh T).cost ≤ C * c ^ 10 := by
  obtain ⟨A, B, hPR⟩ := p2_cgProg q (hPw q k)
  obtain ⟨A', B', hPQ⟩ := p2_scProg (mB q) (fB q)
  set κ := kapQ q k
  set R0 := XProg.toMachineT (cgProg q (hPw q k)) 0 9 0
  set Q0 := XProg.toMachineT (scProg (mB q) (fB q)) 0 9 0
  set ρ := (A + 2 * B + 4) * κ ^ 2 + (A' + 2 * B' + 4) * κ ^ 2 + κ + 17 + R0.states + Q0.states +
    R0.descLen + Q0.descLen
  refine ⟨16 * LC ρ (nQ q), fun Mh T c hc1 hMc hTc => ?_⟩
  have hHc : Mh.time ≤ c := (MLoop.time_le_cost Mh).trans hMc
  set X := (c + 1) ^ 2
  have hX : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hcX : c + 1 ≤ X := Nat.le_self_pow (by norm_num) _
  have e1 := st8B_eq q k T
  have e2 := x0B_eq q T
  have hk12 : 12 * c ≤ κ * c := Nat.mul_le_mul_right _ (by simp only [κ, kapQ]; omega)
  have hkk : κ * (c + 1) = κ * c + κ := by ring
  have hnR : cgB q k T Mh.time + 1 ≤ κ * (c + 1) := by
    unfold cgB; simp only [κ, kapQ] at hkk hk12 ⊢; omega
  have hnQ : st8B q k T + 1 ≤ κ * (c + 1) := by
    simp only [κ, kapQ] at hkk hk12 ⊢; omega
  have hN : x0B q T ≤ ρ * X := by
    have : x0B q T ≤ κ * (c + 1) := by simp only [κ, kapQ] at hkk hk12 ⊢; omega
    have h2 : κ * (c + 1) ≤ κ * X := Nat.mul_le_mul_left _ hcX
    have h3 : κ * X ≤ ρ * X := Nat.mul_le_mul_right _ (by simp only [ρ]; omega)
    omega
  have hRt : (cgM q k T Mh.time).time ≤ ρ * X := by
    have h := time_toMachineT_le hPR 0 9 (cgB q k T Mh.time)
    have h2 : (cgB q k T Mh.time + 1) ^ 2 ≤ κ ^ 2 * X := by
      calc _ ≤ (κ * (c + 1)) ^ 2 := Nat.pow_le_pow_left hnR 2
        _ = κ ^ 2 * X := by ring
    have h3 := Nat.mul_le_mul_left (A + 2 * B + 4) h2
    have h4 : (A + 2 * B + 4) * (κ ^ 2 * X) ≤ ρ * X := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by simp only [ρ]; omega)
    exact h.trans (h3.trans h4)
  have hQt : (scM q k T).time ≤ ρ * X := by
    have h := time_toMachineT_le hPQ 0 9 (st8B q k T)
    have h2 : (st8B q k T + 1) ^ 2 ≤ κ ^ 2 * X := by
      calc _ ≤ (κ * (c + 1)) ^ 2 := Nat.pow_le_pow_left hnQ 2
        _ = κ ^ 2 * X := by ring
    have h3 := Nat.mul_le_mul_left (A' + 2 * B' + 4) h2
    have h4 : (A' + 2 * B' + 4) * (κ ^ 2 * X) ≤ ρ * X := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by simp only [ρ]; omega)
    exact h.trans (h3.trans h4)
  have r1 : 17 ≤ ρ := by simp only [ρ]; omega
  have r2 : R0.states ≤ ρ := by simp only [ρ]; omega
  have r3 : Q0.states ≤ ρ := by simp only [ρ]; omega
  have r4 : R0.descLen ≤ ρ := by simp only [ρ]; omega
  have r5 : Q0.descLen ≤ ρ := by simp only [ρ]; omega
  have hloop := loopC_le (cgM q k T Mh.time) (scM q k T) (x0B q T) (nQ q)
    ρ X hX hRt hQt hN (by rw [cgM, tapes_toMachineT]; exact r1)
    (by rw [scM, tapes_toMachineT]; exact r1)
    (by rw [cgM, states_toMachineT']; exact r2) (by rw [scM, states_toMachineT']; exact r3)
    (by rw [cgM, descLen_toMachineT]; exact r4) (by rw [scM, descLen_toMachineT]; exact r5)
  have hH := MLoop.cost_loopMachine_le_pow Mh (cgM q k T Mh.time) (scM q k T) (x0B q T) (nQ q)
  have hX2 : X ^ 2 ≤ 16 * c ^ 4 := by
    have : c + 1 ≤ 2 * c := by omega
    calc X ^ 2 = (c + 1) ^ 4 := by ring
      _ ≤ (2 * c) ^ 4 := Nat.pow_le_pow_left this 4
      _ = 16 * c ^ 4 := by ring
  calc (hashQ q k Mh T).cost ≤ MLoop.loopC (cgM q k T Mh.time) (scM q k T) (x0B q T) (nQ q) *
        Mh.cost ^ 6 := hH
    _ ≤ (LC ρ (nQ q) * X ^ 2) * c ^ 6 := Nat.mul_le_mul hloop (Nat.pow_le_pow_left hMc 6)
    _ ≤ (LC ρ (nQ q) * (16 * c ^ 4)) * c ^ 6 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hX2)
    _ = 16 * LC ρ (nQ q) * c ^ 10 := by ring

theorem rdB_eq (T : ℕ) : rdB q T = rdB q 0 + 2 * T := by unfold rdB; ring

/-- **The explicit post-processing costs at most `C · c^13`**, `c = CRHash.cost implh`, with `C`
depending only on `q` and `k`. -/
theorem cost_postQ_le : ∃ C : ℕ, ∀ implh : Impl CRHash.sig,
    (postQ q k implh).cost ≤ C * CRHash.cost implh ^ 13 := by
  obtain ⟨CH, hCH⟩ := cost_hashQ_le q k
  obtain ⟨A, B, hR⟩ := p2_rdProg
  set κ := rdB q 0 + 4
  set R1 := (A + 2 * B + 4) * κ ^ 2 + (XProg.toMachineT rdProg 0 9 0).descLen
  set F1 := 8 * outBound q + 15921416
  refine ⟨500000 * (F1 * (decM q).cost) * (500000 * (4 * R1) * CH), fun implh => ?_⟩
  set S := implh.machine CRHash.Alg.setup
  set Mh := implh.machine CRHash.Alg.hash
  set c := CRHash.cost implh
  set T := setupTime implh
  have hc : c = S.time + Mh.time + (S.descLen + Mh.descLen) := rfl
  have hT : T = S.time := rfl
  have hc1 : 1 ≤ c := le_trans Mh.one_le_cost (by unfold Machine.cost; omega)
  have hMc : Mh.cost ≤ c := by unfold Machine.cost; omega
  have hTc : T ≤ c := by omega
  -- the decoding stage
  have h1 : (Carry.onFirst (decM q) (n1B q T)).cost ≤ F1 * (decM q).cost * c := by
    have h := Carry.cost_onFirst_le (decM q) (n1B q T)
    have e : Carry.onFirstFactor (n1B q T) ≤ F1 * c := by
      unfold Carry.onFirstFactor n1B
      have : (8 * outBound q + 15921408) ≤ (8 * outBound q + 15921408) * c :=
        Nat.le_mul_of_pos_right _ hc1
      simp only [F1]
      nlinarith
    calc _ ≤ Carry.onFirstFactor (n1B q T) * (decM q).cost := h
      _ ≤ F1 * c * (decM q).cost := Nat.mul_le_mul_right _ e
      _ = _ := by ring
  -- the reorder
  have h2 : (rdM q T).cost ≤ 4 * R1 * c ^ 2 := by
    have h := cost_toMachineT_le hR 0 9 (rdB q T) κ c (by
      have := rdB_eq q T
      have e : κ * (c + 1) = κ * c + κ := by ring
      have : 4 * c ≤ κ * c := Nat.mul_le_mul_right _ (by simp only [κ]; omega)
      simp only [κ] at e this ⊢; omega)
    have e : (c + 1) ^ 2 ≤ 4 * c ^ 2 := by nlinarith
    calc (rdM q T).cost ≤ R1 * (c + 1) ^ 2 := h
      _ ≤ R1 * (4 * c ^ 2) := Nat.mul_le_mul_left _ e
      _ = _ := by ring
  have h3 := hCH Mh T c hc1 hMc hTc
  have h4 := Machine.cost_andThenLin_le_mul (rdM q T) (hashQ q k Mh T)
  have h5 := Machine.cost_andThenLin_le_mul (Carry.onFirst (decM q) (n1B q T))
    ((rdM q T).andThenLin (hashQ q k Mh T))
  have h6 : ((rdM q T).andThenLin (hashQ q k Mh T)).cost ≤ 500000 * (4 * R1) * CH * c ^ 12 := by
    calc _ ≤ 500000 * (rdM q T).cost * (hashQ q k Mh T).cost := h4
      _ ≤ 500000 * (4 * R1 * c ^ 2) * (CH * c ^ 10) := by gcongr
      _ = _ := by ring
  show (postM q k Mh T).cost ≤ _
  calc (postM q k Mh T).cost ≤ 500000 * (Carry.onFirst (decM q) (n1B q T)).cost *
        ((rdM q T).andThenLin (hashQ q k Mh T)).cost := h5
    _ ≤ 500000 * (F1 * (decM q).cost * c) * (500000 * (4 * R1) * CH * c ^ 12) := by gcongr
    _ = _ := by ring

end Foundations.MerkleDamgard.MDQ
