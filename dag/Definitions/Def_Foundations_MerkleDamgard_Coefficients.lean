import Definitions.Def_Foundations_MerkleDamgard_RoundBounds
/-! # Explicit coefficients for the compression loops
The two loop estimates take their four clock coefficients as inputs. Their
remaining public factors are compiled sizes, parameter word lengths and counts.
-/
namespace Foundations.MerkleDamgard.MDU
open SigabaNeo SigabaNeo.Tape Cslib Turing MDL MDQ MerkleBounds

noncomputable def rho (a b c d κ : ℕ) (R Q : XProg 17) :=
  (a+2*b+4)*κ^2 + (c+2*d+4)*κ^2 + κ + 17 +
  (R.toMachineT 0 9 0).states + (Q.toMachineT 0 9 0).states +
  (R.toMachineT 0 9 0).descLen + (Q.toMachineT 0 9 0).descLen

noncomputable def implC (q : Params) (k sb a b c d : ℕ) :=
  500000*(setM q k sb).cost + 16*LC (rho a b c d (kap q k sb) (rProg q (hPw q k)) qProg) (nRounds q)

noncomputable def hashC (q : Params) (k a b c d : ℕ) :=
  16*LC (rho a b c d (kapQ q k) (cgProg q (hPw q k)) (scProg (mB q) (fB q))) (nQ q)

theorem impl_cost (q : Params) (k secBits A B A' B' : ℕ) (hPR : P2 (rProg q (hPw q k)) A B)
    (hPQ : P2 (qProg) A' B') :
    ∀ implh : Impl CRHash.sig,
    CRHash.cost (mdLoopImpl q k secBits implh) ≤ implC q k secBits A B A' B' * CRHash.cost implh ^ 10 := by
  set κ := kap q k secBits
  set R0 := XProg.toMachineT (rProg q (hPw q k)) 0 9 0
  set Q0 := XProg.toMachineT qProg 0 9 0
  set ρ := (A + 2 * B + 4) * κ ^ 2 + (A' + 2 * B' + 4) * κ ^ 2 + κ + 17 + R0.states + Q0.states +
    R0.descLen + Q0.descLen
  intro implh
  change _ ≤ (500000 * (setM q k secBits).cost + 16 * LC ρ (nRounds q)) * _
  set S := implh.machine CRHash.Alg.setup
  set Mh := implh.machine CRHash.Alg.hash
  set c := CRHash.cost implh
  set T := setupTime implh
  have hc : c = S.time + Mh.time + (S.descLen + Mh.descLen) := rfl
  have hT : T = S.time := rfl
  have hc1 : 1 ≤ c := le_trans Mh.one_le_cost (by unfold Machine.cost; omega)
  set X := (c + 1) ^ 2
  have hX : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hcX : c + 1 ≤ X := Nat.le_self_pow (by norm_num) _
  -- the bounds of the inputs of the glue
  have hnR : rBound q k secBits T Mh.time + 1 ≤ κ * (c + 1) := by
    have e1 := x0Bound_eq q secBits T
    have e2 := stBound_eq q k T
    unfold rBound
    have : κ * (c + 1) = κ * c + κ := by ring
    have hk : 12 * c ≤ κ * c := Nat.mul_le_mul_right _ (by simp only [κ, kap]; omega)
    simp only [κ, kap] at this hk ⊢
    omega
  have hnQ : stBound q k T + 1 ≤ κ * (c + 1) := by
    have e2 := stBound_eq q k T
    have : κ * (c + 1) = κ * c + κ := by ring
    have hk : 12 * c ≤ κ * c := Nat.mul_le_mul_right _ (by simp only [κ, kap]; omega)
    simp only [κ, kap] at this hk ⊢
    omega
  have hN : x0Bound q secBits T ≤ ρ * X := by
    have e1 := x0Bound_eq q secBits T
    have : x0Bound q secBits T ≤ κ * (c + 1) := by
      have e : κ * (c + 1) = κ * c + κ := by ring
      have hk : 12 * c ≤ κ * c := Nat.mul_le_mul_right _ (by simp only [κ, kap]; omega)
      simp only [κ, kap] at e hk ⊢
      omega
    have h2 : κ * (c + 1) ≤ κ * X := Nat.mul_le_mul_left _ hcX
    have h3 : κ * X ≤ ρ * X := Nat.mul_le_mul_right _ (by simp only [ρ]; omega)
    omega
  have hRt : (rM q k secBits T Mh.time).time ≤ ρ * X := by
    have h := time_toMachineT_le hPR 0 9 (rBound q k secBits T Mh.time)
    have h2 : (rBound q k secBits T Mh.time + 1) ^ 2 ≤ κ ^ 2 * X := by
      calc _ ≤ (κ * (c + 1)) ^ 2 := Nat.pow_le_pow_left hnR 2
        _ = κ ^ 2 * X := by ring
    have h3 := Nat.mul_le_mul_left (A + 2 * B + 4) h2
    have h4 : (A + 2 * B + 4) * (κ ^ 2 * X) ≤ ρ * X := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by simp only [ρ]; omega)
    exact h.trans (h3.trans h4)
  have hQt : (qM q k T).time ≤ ρ * X := by
    have h := time_toMachineT_le hPQ 0 9 (stBound q k T)
    have h2 : (stBound q k T + 1) ^ 2 ≤ κ ^ 2 * X := by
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
  have hloop := loopC_le (rM q k secBits T Mh.time) (qM q k T) (x0Bound q secBits T) (nRounds q)
    ρ X hX hRt hQt hN (by rw [rM, tapes_toMachineT]; exact r1) (by rw [qM, tapes_toMachineT]; exact r1)
    (by rw [rM, states_toMachineT']; exact r2) (by rw [qM, states_toMachineT']; exact r3)
    (by rw [rM, descLen_toMachineT]; exact r4) (by rw [qM, descLen_toMachineT]; exact r5)
  -- the hash machine
  have hH := MLoop.cost_loopMachine_le_pow Mh (rM q k secBits T Mh.time) (qM q k T)
    (x0Bound q secBits T) (nRounds q)
  have hMc : Mh.cost ≤ c := by unfold Machine.cost; omega
  have hX2 : X ^ 2 ≤ 16 * c ^ 4 := by
    have : c + 1 ≤ 2 * c := by omega
    calc X ^ 2 = (c + 1) ^ 4 := by ring
      _ ≤ (2 * c) ^ 4 := Nat.pow_le_pow_left this 4
      _ = 16 * c ^ 4 := by ring
  have hHc : (hashM q k secBits Mh T).cost ≤ 16 * LC ρ (nRounds q) * c ^ 10 := by
    calc (hashM q k secBits Mh T).cost ≤ MLoop.loopC (rM q k secBits T Mh.time) (qM q k T)
          (x0Bound q secBits T) (nRounds q) * Mh.cost ^ 6 := hH
      _ ≤ (LC ρ (nRounds q) * X ^ 2) * c ^ 6 :=
          Nat.mul_le_mul hloop (Nat.pow_le_pow_left hMc 6)
      _ ≤ (LC ρ (nRounds q) * (16 * c ^ 4)) * c ^ 6 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hX2)
      _ = 16 * LC ρ (nRounds q) * c ^ 10 := by ring
  -- the generator
  have hSc : ((setM q k secBits).andThenLin S).cost ≤ 500000 * (setM q k secBits).cost * c ^ 10 := by
    have h1 := Machine.cost_andThenLin_le_mul (setM q k secBits) S
    have h2 : S.cost ≤ c := by unfold Machine.cost; omega
    have h3 : c ≤ c ^ 10 := Nat.le_self_pow (by norm_num) c
    calc _ ≤ 500000 * (setM q k secBits).cost * S.cost := h1
      _ ≤ 500000 * (setM q k secBits).cost * c ^ 10 := Nat.mul_le_mul_left _ (h2.trans h3)
  have e : CRHash.cost (mdLoopImpl q k secBits implh) =
      ((setM q k secBits).andThenLin S).cost + (hashM q k secBits Mh T).cost := by
    simp only [CRHash.cost, Machine.cost, mdLoopImpl, CRHash.Alg.hash, CRHash.Alg.setup]
    simp only [show ((1 : Fin 2) = 0) = False by decide, if_false, if_true, S, Mh, T,
      CRHash.Alg.setup, CRHash.Alg.hash]
    ring
  rw [e]
  have : (500000 * (setM q k secBits).cost + 16 * LC ρ (nRounds q)) * c ^ 10 =
      500000 * (setM q k secBits).cost * c ^ 10 + 16 * LC ρ (nRounds q) * c ^ 10 := by ring
  omega

theorem hash_cost (q : Params) (k  A B A' B' : ℕ) (hPR : P2 (cgProg q (hPw q k)) A B)
    (hPQ : P2 (scProg (mB q) (fB q)) A' B') :
    ∀ (Mh : Machine) (T c : ℕ), 1 ≤ c → Mh.cost ≤ c → T ≤ c →
    (hashQ q k Mh T).cost ≤ hashC q k A B A' B' * c ^ 10 := by
  set κ := kapQ q k
  set R0 := XProg.toMachineT (cgProg q (hPw q k)) 0 9 0
  set Q0 := XProg.toMachineT (scProg (mB q) (fB q)) 0 9 0
  set ρ := (A + 2 * B + 4) * κ ^ 2 + (A' + 2 * B' + 4) * κ ^ 2 + κ + 17 + R0.states + Q0.states +
    R0.descLen + Q0.descLen
  intro Mh T c hc1 hMc hTc
  change _ ≤ (16 * LC ρ (nQ q)) * _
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

end Foundations.MerkleDamgard.MDU
