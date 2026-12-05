import Definitions.Def_Foundations_RSATDF_GenMach

/-!
# The RSA key generator machine: a cubic clock

`time_le_Y`: with `Y` above every atom of the clock (`Yok`), the machine's time is at most
`40000 Y^3`.
-/

namespace Foundations.RSATDF.Gen

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog

theorem sq_le_cube {Y : ℕ} (hY : 1 ≤ Y) : Y * Y ≤ Y ^ 3 := by
  rw [pow_succ, pow_two]; exact Nat.le_mul_of_pos_right _ hY

theorem lin_le_cube {Y : ℕ} (hY : 1 ≤ Y) : Y ≤ Y ^ 3 :=
  (Nat.le_mul_of_pos_right _ hY).trans (sq_le_cube hY)

namespace Cfg

variable (c : Cfg)

/-- The atoms of the clock are below `Y`. -/
structure Yok (ℓ W T : ℕ) (fb : ℕ × ℕ) (ew : List Bool) (Y : ℕ) : Prop where
  y1 : 20 ≤ Y
  y2 : 2 * ℓ ≤ Y
  y3 : 2 * W + 7 ≤ Y
  y4 : Prog.timeBound c.P ℓ ≤ Y
  y5 : Prog.timeBound c.Q W ≤ Y
  y6 : c.kP + 2 ≤ Y
  y7 : c.Bend ℓ W T fb + pcount (finA3 W ew) + c.kQ + 3 ≤ Y

theorem tBody_le {ℓ W B Y : ℕ} (h1 : 2 * ℓ ≤ Y) (h2 : B ≤ Y) (h3 : Prog.timeBound c.P ℓ ≤ Y)
    (h4 : c.kP + 2 ≤ Y) (h5 : 2 * W + 7 ≤ Y) (h6 : Prog.timeBound c.Q W ≤ Y)
    (h7 : c.kQ + 3 ≤ Y) (h8 : 20 ≤ Y) : c.tBody ℓ W B ≤ 50 * (Y * Y) := by
  unfold tBody
  generalize Prog.timeBound c.P ℓ = TP at *
  generalize Prog.timeBound c.Q W = TQ at *
  generalize c.kP = kP at *
  generalize c.kQ = kQ at *
  have f : ∀ X : ℕ, X ≤ Y → 2 * (B + X) + 5 ≤ 2 * (Y + Y) + 5 := fun X hX =>
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add h2 hX)) 5
  have a1 := Nat.mul_le_mul h1 (f _ h1)
  have a2 := Nat.mul_le_mul h4 (f _ h4)
  have a3 := Nat.mul_le_mul h5 (f _ h5)
  have a4 := Nat.mul_le_mul h7 (f _ h7)
  have a5 := Nat.mul_le_mul h8 (f _ h8)
  have a7 : Y ≤ Y * Y := Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by norm_num) h8)
  have e6 : Y * (2 * (Y + Y) + 5) = 4 * (Y * Y) + 5 * Y := by ring
  rw [e6] at a1 a2 a3 a4 a5
  have g1 : 2 * B + 3 ≤ 3 * Y + 3 := by linarith
  have g2 : 2 * (2 * (B + 2) + 5) ≤ 18 * Y := by linarith
  linarith

theorem tscan_le {ℓ W B Y : ℕ} (h1 : 2 * ℓ ≤ Y) (h2 : B ≤ Y) (h3 : Prog.timeBound c.P ℓ ≤ Y)
    (h4 : c.kP + 2 ≤ Y) (h5 : 2 * W + 7 ≤ Y) (h6 : Prog.timeBound c.Q W ≤ Y)
    (h7 : c.kQ + 3 ≤ Y) (h8 : 20 ≤ Y) :
    B * (2 * B + 3 + c.tBody ℓ W B + 1) + 2 ≤ 60 * Y ^ 3 := by
  have t := c.tBody_le h1 h2 h3 h4 h5 h6 h7 h8
  have a1 : B * (2 * B + 3 + c.tBody ℓ W B + 1) ≤ Y * (2 * Y + 4 + 50 * (Y * Y)) :=
    Nat.mul_le_mul h2 (by omega)
  have a2 : Y * (2 * Y + 4 + 50 * (Y * Y)) = 2 * (Y * Y) + 4 * Y + 50 * Y ^ 3 := by ring
  have a3 := sq_le_cube (Y := Y) (by omega)
  have a4 := lin_le_cube (Y := Y) (by omega)
  have a5 : 2 ≤ Y ^ 3 := by omega
  omega

theorem tFin_le {ℓ W B Y : ℕ} (fb : ℕ × ℕ) (ew : List Bool)
    (h : B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W) + pcount (outP ℓ W) +
      pcount (finA3 W ew) + c.kQ + 3 ≤ Y) (h6 : Prog.timeBound c.Q W ≤ Y) (h8 : 20 ≤ Y) :
    c.tFin ℓ W B fb ew ≤ 20000 * Y ^ 3 := by
  unfold tFin
  simp only []
  have b1 : (B + pcount (finA1 ℓ W fb) + 1) ^ 3 ≤ 8 * Y ^ 3 := by
    calc (B + pcount (finA1 ℓ W fb) + 1) ^ 3 ≤ (2 * Y) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * Y ^ 3 := by ring
  have b2 : (B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W) + 1) ^ 3 ≤ 8 * Y ^ 3 := by
    calc (B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W) + 1) ^ 3 ≤ (2 * Y) ^ 3 :=
          Nat.pow_le_pow_left (by omega) 3
      _ = 8 * Y ^ 3 := by ring
  have m : ∀ a b : ℕ, a ≤ Y → b ≤ 2 * Y + 5 → a * b ≤ 7 * (Y * Y) := fun a b ha hb =>
    (Nat.mul_le_mul ha hb).trans (by
      have : Y ≤ Y * Y := Nat.le_mul_of_pos_right _ (by omega)
      have e : Y * (2 * Y + 5) = 2 * (Y * Y) + 5 * Y := by ring
      omega)
  have c1 := m (pcount (finA1 ℓ W fb)) (2 * (B + pcount (finA1 ℓ W fb)) + 5) (by omega) (by omega)
  have c2 := m (pcount (finA2 ℓ W)) (2 * (B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W)) + 5)
    (by omega) (by omega)
  have c3 := m (pcount (finA3 W ew)) (2 * (B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W) +
    pcount (finA3 W ew)) + 5) (by omega) (by omega)
  have c4 := m (c.kQ + 3) (2 * (B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W) + (c.kQ + 3)) + 5)
    (by omega) (by omega)
  have c5 := m (pcount (outP ℓ W)) (2 * (B + pcount (finA1 ℓ W fb) + pcount (finA2 ℓ W) +
    pcount (outP ℓ W)) + 5) (by omega) (by omega)
  have a3 := sq_le_cube (Y := Y) (by omega)
  have a4 := lin_le_cube (Y := Y) (by omega)
  omega

/-- **A cubic clock.** -/
theorem time_le_Y {ℓ W T Y : ℕ} (ew : List Bool) (fb : ℕ × ℕ) (hℓ : 1 ≤ ℓ) (hℓW : ℓ ≤ W)
    (hew : ew.length = W) (hY : c.Yok ℓ W T fb ew Y) :
    (c.mach ℓ W T ew fb).time ≤ 40000 * Y ^ 3 := by
  have h0 := c.time_mach_le (T := T) ew fb hℓ hℓW hew
  have hB : c.B1 ℓ W T ≤ c.B2 ℓ W T ∧ c.B2 ℓ W T ≤ c.Bend ℓ W T fb := by
    unfold Bend B2; omega
  have hY7 := hY.y7
  have s1 := c.tscan_le (B := c.B1 ℓ W T) hY.y2 (by omega) hY.y4 hY.y6 hY.y3 hY.y5 (by omega)
    hY.y1
  have s2 := c.tscan_le (B := c.B2 ℓ W T) hY.y2 (by omega) hY.y4 hY.y6 hY.y3 hY.y5 (by omega)
    hY.y1
  have s3 := c.tFin_le (B := c.B2 ℓ W T) fb ew (by unfold Bend at hY7; omega) hY.y5 hY.y1
  have hpc : pc ℓ T + (T + 2) ≤ c.B1 ℓ W T := by unfold B1; omega
  have hBs : c.Bs ℓ W + pc ℓ T + (T + 2) ≤ c.B1 ℓ W T := by unfold B1; omega
  have m : ∀ a b : ℕ, a ≤ Y → b ≤ 2 * Y + 5 → a * b ≤ 7 * (Y * Y) := fun a b ha hb =>
    (Nat.mul_le_mul ha hb).trans (by
      have : Y ≤ Y * Y := Nat.le_mul_of_pos_right _ (by have := hY.y1; omega)
      have e : Y * (2 * Y + 5) = 2 * (Y * Y) + 5 * Y := by ring
      omega)
  have c1 := m (pc ℓ T) (2 * (c.Bs ℓ W + pc ℓ T) + 5) (by omega) (by omega)
  have c2 := m (T + 2) (2 * (c.Bs ℓ W + pc ℓ T + (T + 2)) + 5) (by omega) (by omega)
  have c3 := m (T + 2) (2 * (c.B1 ℓ W T + (T + 2)) + 5) (by unfold B2 at hB; omega)
    (by unfold B2 at hB; omega)
  have a3 := sq_le_cube (Y := Y) (by have := hY.y1; omega)
  have a4 := lin_le_cube (Y := Y) (by have := hY.y1; omega)
  unfold tG at h0
  omega

end Cfg

end Foundations.RSATDF.Gen
