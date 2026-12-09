import Definitions.Def_Foundations_MerkleDamgard_LoopMachines

/-!
# The cost of the Merkle–Damgård loop implementation

`Def_Foundations_MerkleDamgard_LoopMachines` builds `mdLoopImpl q k λ implh`: the generator of
`implh` behind a constant parameter rewriting, and the hash as the loop machine
`MLoop.loopMachine Mh R Q N K` with one copy of the compression machine `Mh`. Here its cost is
bounded by a polynomial of fixed degree in the cost `c` of `implh`:

* `time_toMachineT_le`: a framed program with a quadratic clock (`P2 p A B`) compiles to a machine
  whose clock is at most `(A + 2B + 4)(n+1)²` on inputs of at most `n` bits; its description does
  not depend on `n`.
* `loopC_le`: if the clocks of `R`, `Q` and the input bound `N` are at most `ρ X` and the tapes,
  states and description lengths of `R`, `Q` at most `ρ`, then `MLoop.loopC R Q N K ≤ LC ρ K · X²`.
  For the glue of Merkle–Damgård, `X = (c+1)²` (the inputs of `R` are linear in `|Λ| ≤ c` and in
  the output length `≤ c` of `Mh`, and the glue programs are quadratic).
* **`cost_mdLoopImpl_le`**: `CRHash.cost (mdLoopImpl q k λ implh) ≤ mdLoopC q k λ · c^10`, with
  `mdLoopC` depending only on `q, k, λ` (degree `6` from the loop machine, `4` from the glue).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MerkleDamgard.MDL

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MRoutine

/-! ### Compiled programs with quadratic clocks -/

theorem time_toMachineT_le {k : ℕ} {p : XProg k} {A B : ℕ} (h : P2 p A B) (i o : Fin k) (n : ℕ) :
    (XProg.toMachineT p i o n).time ≤ (A + 2 * B + 4) * (n + 1) ^ 2 := by
  have h1 := Kit.totalTimeT_le (h n) i o
  show XProg.totalTimeT p i o n ≤ _
  have : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  nlinarith

theorem descLen_toMachineT {k : ℕ} (p : XProg k) (i o : Fin k) (n : ℕ) :
    (XProg.toMachineT p i o n).descLen = (XProg.toMachineT p i o 0).descLen := rfl

theorem states_toMachineT' {k : ℕ} (p : XProg k) (i o : Fin k) (n : ℕ) :
    (XProg.toMachineT p i o n).states = (XProg.toMachineT p i o 0).states := rfl

theorem tapes_toMachineT {k : ℕ} (p : XProg k) (i o : Fin k) (n : ℕ) :
    (XProg.toMachineT p i o n).tapes = k := rfl

/-! ### The constant of the loop machine -/

/-- The constant of `loopC_le`. -/
def LC (ρ K : ℕ) : ℕ :=
  K * (36 + ((5 * ρ + 8) * (ρ + 1) + 10) + 7000 * (3 * ρ + K + 2) ^ 2) +
    ((5 * ρ + 8) * (ρ + 1) + 10) + 100 * (3 * ρ + K + 2) ^ 2 +
    6 * (20 + (60 * K + 2 * (10 + ρ * (ρ + 1) + 4 * ρ) + 4000)) * 3 ^ 15 * ρ ^ 4 *
      (92 + 16 * ρ + (60 * K + 2 * (10 + ρ * (ρ + 1) + 4 * ρ) + 4000))

theorem machTime_le' (R : Machine) (ρ X : ℕ) (hX : 1 ≤ X) (hR : R.time ≤ ρ * X)
    (hRt : R.tapes ≤ ρ) : machTime R ≤ ((5 * ρ + 8) * (ρ + 1) + 10) * X := by
  have h := MLoop.machTime_le R
  have h1 : (5 * R.tapes + 8) * (R.time + 1) ≤ (5 * ρ + 8) * (ρ * X + X) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem machStates_le' (R : Machine) (ρ X : ℕ) (hX : 1 ≤ X) (hR : R.time ≤ ρ * X)
    (hRt : R.tapes ≤ ρ) (hRs : R.states ≤ ρ) :
    machStates R ≤ (10 + ρ * (ρ + 1) + 4 * ρ) * X := by
  unfold machStates
  have h1 : R.states * (R.time + 1) ≤ ρ * (ρ * X + X) := Nat.mul_le_mul hRs (by omega)
  nlinarith

/-- **The constant of the loop machine is quadratic in `X`.** -/
theorem loopC_le (R Q : Machine) (N K ρ X : ℕ) (hX : 1 ≤ X) (hR : R.time ≤ ρ * X)
    (hQ : Q.time ≤ ρ * X) (hN : N ≤ ρ * X) (hRt : R.tapes ≤ ρ) (hQt : Q.tapes ≤ ρ)
    (hRs : R.states ≤ ρ) (hQs : Q.states ≤ ρ) (hRd : R.descLen ≤ ρ) (hQd : Q.descLen ≤ ρ) :
    MLoop.loopC R Q N K ≤ LC ρ K * X ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = (5 * ρ + 8) * (ρ + 1) + 10 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 3 * ρ + K + 2 := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 60 * K + 2 * (10 + ρ * (ρ + 1) + 4 * ρ) + 4000 := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 10 + ρ * (ρ + 1) + 4 * ρ := ⟨_, rfl⟩
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX1 : 1 ≤ X ^ 2 := by nlinarith
  have hmR := machTime_le' R ρ X hX hR hRt
  have hmQ := machTime_le' Q ρ X hX hQ hQt
  rw [← hm] at hmR hmQ
  have hsR := machStates_le' R ρ X hX hR hRt hRs
  have hsQ := machStates_le' Q ρ X hX hQ hQt hQs
  rw [← hμ] at hsR hsQ
  obtain ⟨D, hD0⟩ : ∃ D, D = 1 + (N + K + R.time + Q.time + 1) := ⟨_, rfl⟩
  have hD : D ≤ d * X := by
    have : K + 2 ≤ (K + 2) * X := Nat.le_mul_of_pos_right _ hX
    have e : d * X = 3 * (ρ * X) + (K + 2) * X := by rw [hd]; ring
    omega
  have hD2 : D ^ 2 ≤ d ^ 2 * X ^ 2 := by
    calc _ ≤ (d * X) ^ 2 := Nat.pow_le_pow_left hD 2
      _ = _ := by ring
  have t1 : m * X ≤ m * X ^ 2 := Nat.mul_le_mul_left _ hX2
  have htC : MLoop.tC R Q N K ≤ (K * (36 + m + 7000 * d ^ 2) + m + 100 * d ^ 2) * X ^ 2 := by
    unfold MLoop.tC
    rw [← hD0]
    have e1 : 36 + machTime R + 7000 * D ^ 2 ≤ (36 + m + 7000 * d ^ 2) * X ^ 2 := by
      have e : (36 + m + 7000 * d ^ 2) * X ^ 2 = 36 * X ^ 2 + m * X ^ 2 + 7000 * (d ^ 2 * X ^ 2) := by
        ring
      omega
    have e2 := Nat.mul_le_mul_left K e1
    have e : (K * (36 + m + 7000 * d ^ 2) + m + 100 * d ^ 2) * X ^ 2 =
        K * ((36 + m + 7000 * d ^ 2) * X ^ 2) + m * X ^ 2 + 100 * (d ^ 2 * X ^ 2) := by ring
    omega
  have hsC : MLoop.sC R Q K ≤ σ * X := by
    unfold MLoop.sC
    have : 60 * K + 4000 ≤ (60 * K + 4000) * X := Nat.le_mul_of_pos_right _ hX
    have e : σ * X = (60 * K + 4000) * X + 2 * (μ * X) := by rw [hσ, hμ]; ring
    omega
  have hdd : (R.descLen * Q.descLen) ^ 2 ≤ ρ ^ 4 := by
    calc (R.descLen * Q.descLen) ^ 2 ≤ (ρ * ρ) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul hRd hQd) 2
      _ = ρ ^ 4 := by ring
  have a1 : 20 + MLoop.sC R Q K ≤ (20 + σ) * X := by
    have : 20 ≤ 20 * X := Nat.le_mul_of_pos_right _ hX
    have e : (20 + σ) * X = 20 * X + σ * X := by ring
    omega
  have a2 : 92 + 8 * R.tapes + 8 * Q.tapes + MLoop.sC R Q K ≤ (92 + 16 * ρ + σ) * X := by
    have : 92 + 16 * ρ ≤ (92 + 16 * ρ) * X := Nat.le_mul_of_pos_right _ hX
    have e : (92 + 16 * ρ + σ) * X = (92 + 16 * ρ) * X + σ * X := by ring
    omega
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 6 a1)
    (le_refl (3 ^ 15))) hdd) a2
  have e : 6 * ((20 + σ) * X) * 3 ^ 15 * ρ ^ 4 * ((92 + 16 * ρ + σ) * X) =
      6 * (20 + σ) * 3 ^ 15 * ρ ^ 4 * (92 + 16 * ρ + σ) * X ^ 2 := by ring
  rw [e] at h2
  have e2 : LC ρ K * X ^ 2 = (K * (36 + m + 7000 * d ^ 2) + m + 100 * d ^ 2) * X ^ 2 +
        6 * (20 + σ) * 3 ^ 15 * ρ ^ 4 * (92 + 16 * ρ + σ) * X ^ 2 := by
    rw [LC, hm, hd, hσ]; ring
  rw [e2]
  unfold MLoop.loopC
  exact Nat.add_le_add htC h2

/-! ### The cost of the implementation -/

section ImplCost

variable (q : Params) (k secBits : ℕ)

theorem x0Bound_eq (T : ℕ) : x0Bound q secBits T = x0Bound q secBits 0 + 2 * T := by
  unfold x0Bound; ring

theorem stBound_eq (T : ℕ) : stBound q k T = stBound q k 0 + 6 * T := by
  unfold stBound; ring

/-- The linear factor of the input bounds of the glue. -/
def kap : ℕ := x0Bound q secBits 0 + stBound q k 0 + 12

/-- **The cost of the Merkle–Damgård loop implementation** is at most `C · c^10`, `c` the cost of
the compression implementation, with `C` depending only on `q, k, λ`. -/
theorem cost_mdLoopImpl_le : ∃ C : ℕ, ∀ implh : Impl CRHash.sig,
    CRHash.cost (mdLoopImpl q k secBits implh) ≤ C * CRHash.cost implh ^ 10 := by
  obtain ⟨A, B, hPR⟩ := p2_rProg q (hPw q k)
  obtain ⟨A', B', hPQ⟩ := p2_qProg
  set κ := kap q k secBits
  set R0 := XProg.toMachineT (rProg q (hPw q k)) 0 9 0
  set Q0 := XProg.toMachineT qProg 0 9 0
  set ρ := (A + 2 * B + 4) * κ ^ 2 + (A' + 2 * B' + 4) * κ ^ 2 + κ + 17 + R0.states + Q0.states +
    R0.descLen + Q0.descLen
  refine ⟨500000 * (setM q k secBits).cost + 16 * LC ρ (nRounds q), fun implh => ?_⟩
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

end ImplCost

end Foundations.MerkleDamgard.MDL
