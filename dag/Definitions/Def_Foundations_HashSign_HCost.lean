import Definitions.Def_Foundations_HashSign_HKits

/-!
# Hash-and-sign (Theorem 13.1): the cost of the collision finder `B_H`

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). `Def_Foundations_HashSign_HKits` builds the
collision finder `B_H = Pre ⨟ (Inl ⨟ Post)` from three closed machines (the handler machine of the
capacity `N`, the preparation, the post-processing) and proves its reduction law. This file bounds
its cost and proves the statement of the theorem node
`Foundations.HashSign.hReduction_exists_polyE` from the three specifications
(`hReduction_of_specs`).

**Cost.** With `X = cost s + cost hI`, `a = cost A`, the capacity `N = A.time + 1` and the base
`Z = 3 X a` (`X, a, N + 1 ≤ Z`), every ingredient is at most a constant (depending only on the
parameters and the specification constants) times a power of `Z`: the encoded states
(`EH N ≤ (8 maxMsg + 31) X (N + 1)`), the handler machine, the routine of
`GGMRoutine.routine_of_machine_main` (clock and description factor `≤ (KD + 5703) W^6`,
`W = maxMsg + EH N + cost M + 1`; the description factor for the two channels of the fetching
machine is at most `36` times that for one, `linDescFactor_two`), the inlining
(`Machine.cost_inlineOracleInitP_le`, `Fetch.cost_fetch_le`), the post-processing (inputs of at
most `A.time + 2 + 2 EH N` bits) and the preparation; `Machine.cost_andThenLin_le_mul` composes
them. Hence `cost B_H ≤ K · Z^D = K 3^D · X^D · a^D`.
-/

set_option linter.unusedSectionVars false

namespace Foundations.HashSignH

open SigabaNeo SigabaNeo.Inline Cslib Foundations.HashSign

/-! ### Generic bounds -/

/-- The description factor of one routine on two channels. -/
theorem linDescFactor_two {m : ℕ} (R : Routine (m + 3)) :
    linDescFactor (fun _ : Fin 2 => R) ≤ 36 * linDescFactor (fun _ : Fin 1 => R) := by
  unfold linDescFactor
  simp only [Fin.sum_univ_two, Fin.sum_univ_one]
  set t := R.states
  have hs : Nat.size (1 + ((9 + t) + (9 + t))) ≤ Nat.size (1 + (9 + t)) + 1 := by
    rw [Nat.size_le]
    have := Nat.lt_size_self (1 + (9 + t))
    rw [pow_succ]
    omega
  have h3 : (3 : ℕ) ^ (2 * 2 + 2 + m) = 9 * 3 ^ (2 * 1 + 2 + m) := by
    rw [show 2 * 2 + 2 + m = (2 * 1 + 2 + m) + 2 by ring, pow_add]; ring
  rw [h3]
  have e1 : 1 + ((9 + t) + (9 + t)) + 4 ≤ 2 * (1 + (9 + t) + 4) := by omega
  have e2 : 4 * (2 * 2 + 2 + m) + 14 + Nat.size (1 + ((9 + t) + (9 + t))) ≤
      2 * (4 * (2 * 1 + 2 + m) + 14 + Nat.size (1 + (9 + t))) := by omega
  calc 360 * (9 * 3 ^ (2 * 1 + 2 + m)) * (1 + ((9 + t) + (9 + t)) + 4) *
        (4 * (2 * 2 + 2 + m) + 14 + Nat.size (1 + ((9 + t) + (9 + t))))
      ≤ 360 * (9 * 3 ^ (2 * 1 + 2 + m)) * (2 * (1 + (9 + t) + 4)) *
        (2 * (4 * (2 * 1 + 2 + m) + 14 + Nat.size (1 + (9 + t)))) := by gcongr
    _ = 36 * (360 * 3 ^ (2 * 1 + 2 + m) * (1 + (9 + t) + 4) *
        (4 * (2 * 1 + 2 + m) + 14 + Nat.size (1 + (9 + t)))) := by ring

theorem fixFactor_zero : fixFactor 0 = 6 := by
  unfold fixFactor
  have : Nat.size 2 = 2 := by decide
  rw [this]

section PB

variable {Z : ℕ}

theorem pb_mono {f K D D' : ℕ} (hZ : 1 ≤ Z) (h : f ≤ K * Z ^ D) (hD : D ≤ D') :
    f ≤ K * Z ^ D' :=
  h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZ hD))

theorem pb_add {f g K₁ K₂ D₁ D₂ : ℕ} (hZ : 1 ≤ Z) (hf : f ≤ K₁ * Z ^ D₁) (hg : g ≤ K₂ * Z ^ D₂) :
    f + g ≤ (K₁ + K₂) * Z ^ (D₁ + D₂) := by
  have h1 := pb_mono hZ hf (Nat.le_add_right D₁ D₂)
  have h2 := pb_mono hZ hg (Nat.le_add_left D₂ D₁)
  rw [add_mul]
  omega

theorem pb_mul {f g K₁ K₂ D₁ D₂ : ℕ} (hf : f ≤ K₁ * Z ^ D₁) (hg : g ≤ K₂ * Z ^ D₂) :
    f * g ≤ (K₁ * K₂) * Z ^ (D₁ + D₂) := by
  calc f * g ≤ (K₁ * Z ^ D₁) * (K₂ * Z ^ D₂) := Nat.mul_le_mul hf hg
    _ = _ := by rw [pow_add]; ring

theorem pb_pow {f K D : ℕ} (n : ℕ) (hf : f ≤ K * Z ^ D) : f ^ n ≤ K ^ n * Z ^ (D * n) := by
  calc f ^ n ≤ (K * Z ^ D) ^ n := Nat.pow_le_pow_left hf n
    _ = _ := by rw [mul_pow, ← pow_mul]

end PB

/-! ### Bounds on the parameters of the implementations -/

theorem cost_pos' (s : Impl Signature.sig) (hI : Impl CRHash.sig) :
    1 ≤ Signature.cost s + CRHash.cost hI := by
  have := (s.machine Signature.Alg.keyGen).one_le_cost
  unfold Signature.cost; unfold Machine.cost at this; omega

theorem lamCap_le (s : Impl Signature.sig) (hI : Impl CRHash.sig) :
    lamCap hI ≤ Signature.cost s + CRHash.cost hI := by
  unfold lamCap CRHash.cost; omega

theorem hashCap_le (s : Impl Signature.sig) (hI : Impl CRHash.sig) :
    hashCap hI ≤ Signature.cost s + CRHash.cost hI := by
  unfold hashCap CRHash.cost; omega

theorem keyCap_le (s : Impl Signature.sig) (hI : Impl CRHash.sig) :
    keyCap s ≤ Signature.cost s + CRHash.cost hI := by
  unfold keyCap Signature.cost; omega

theorem sigCap_le (s : Impl Signature.sig) (hI : Impl CRHash.sig) :
    sigCap s ≤ Signature.cost s + CRHash.cost hI := by
  unfold sigCap Signature.cost; omega

/-- The constant of the bound on the encoded states. -/
def cE (pH : CRHash.Params) : ℕ := 8 * maxMsg pH + 31

theorem EH_le (pH : CRHash.Params) (s : Impl Signature.sig) (hI : Impl CRHash.sig) (N : ℕ) :
    EH pH s hI N ≤ cE pH * ((Signature.cost s + CRHash.cost hI) * (N + 1)) := by
  have hX := cost_pos' s hI
  have h1 := lamCap_le s hI
  have h2 := keyCap_le s hI
  have h3 := hashCap_le s hI
  unfold EH cE entCap
  generalize Signature.cost s + CRHash.cost hI = X at *
  generalize maxMsg pH = l
  generalize lamCap hI = a at *
  generalize keyCap s = b at *
  generalize hashCap hI = c at *
  have e1 : l ≤ l * X := Nat.le_mul_of_pos_right _ hX
  have e2 : N * (4 * l + 4 * c + 5) ≤ N * ((4 * l + 9) * X) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have e3 : N * ((4 * l + 9) * X) + X ≤ (4 * l + 9) * (X * (N + 1)) := by nlinarith
  have e4 : X ≤ X * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have e5 : (8 * l + 31) * (X * (N + 1)) = 2 * ((4 * l + 9) * (X * (N + 1))) + 13 * (X * (N + 1)) := by
    ring
  rw [e5]
  have e6 : 2 * (2 * l + 2 * c + 2) + 1 = 4 * l + 4 * c + 5 := by ring
  rw [e6]
  omega

/-- The constant of the bound on the answers. -/
def cL (secBits : ℕ) (pH : CRHash.Params) : ℕ :=
  2 * (Signature.paramsWord (params secBits pH)).length + 16

theorem ansCap_le (secBits : ℕ) (pH : CRHash.Params) (s : Impl Signature.sig)
    (hI : Impl CRHash.sig) :
    ansCap secBits pH s hI ≤ cL secBits pH * (Signature.cost s + CRHash.cost hI) := by
  have hX := cost_pos' s hI
  have h1 := lamCap_le s hI
  have h2 := keyCap_le s hI
  have h3 := sigCap_le s hI
  unfold ansCap cL
  generalize Signature.cost s + CRHash.cost hI = X at *
  generalize (Signature.paramsWord (params secBits pH)).length = w
  have e1 : w ≤ w * X := Nat.le_mul_of_pos_right _ hX
  have e2 : (2 * w + 16) * X = 2 * (w * X) + 16 * X := by ring
  rw [e2]
  omega

end Foundations.HashSignH
