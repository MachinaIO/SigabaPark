import Definitions.Def_Foundations_CramerShoup_Hide
import Definitions.Def_Foundations_PKE_OneCCAtoCCA

/-!
# The Cramer–Shoup scheme `E_CS`: CCA security with bits (Theorems 12.9 and 12.1)

Boneh–Shoup (v0.6), Theorem 12.9 (p. 489) with Theorem 12.1 (p. 457): `E_CS` is CCA secure if DDH
holds in `G`, `H'` is target collision resistant, `H` is a secure KDF and `E_s` is 1CCA secure.

* `oneCCA_sq_le`: the law-level 1CCA bound (`advantage_le`, with the two information-theoretic
  steps now proved: `rejectBound_holds`, `hideClose_holds`) and the premises with `k`, `λ_T`, `λ_K`,
  `λ_S` bits give, for every 1CCA adversary `B` whose wrappers cost at most `N · cost B`,
  `1CCAadv[B]² ≤ eps N S q c (cost B)` with
  `eps N S q c x = 8 (N x S + (2 statErr(q, c, x))²)` and
  `S = 2/2^k + 2/2^{λ_T} + 2/2^{λ_K} + 1/2^{λ_S}` (`(y₁ + ⋯ + y₈)² ≤ 8 Σ yᵢ²`).
* `hpar_of_conditions`: with `N · F ≤ M`, `1 ≤ M`, `c = 1 + q/2^t` and the explicit conditions

    `2^{3λ+7} M ≤ 2^k`, `2^{3λ+7} M ≤ 2^{λ_T}`, `2^{3λ+7} M ≤ 2^{λ_K}`, `2^{3λ+6} M ≤ 2^{λ_S}`,
    `2^{λ+8} q ≤ 2^t`, `2^{2λ+9} M ≤ q`,

  every cost `c' < 2^λ` has `2^λ c'² eps(F c') ≤ c'` (the condition of
  `PKE.ccaSecure_of_hybrid`). The cubes `2^{3λ}` pay for the hybrid over at most `cost A < 2^λ`
  encryption queries (Theorem 12.1); `q ≥ 2^{2λ+9} M` pays for the `c⁴ T/q` rejection term.
* `ccaSecure_of_parts`: CCA security with `λ` bits, given the wrappers of `advantage_le` and the
  hybrid adversaries `B_j` of Theorem 12.1 (with their cost factors `N`, `F`).
-/

namespace Foundations

open SigabaNeo Cslib DLog NumberKit
open scoped ENNReal

namespace CramerShoup

/-- The squared 1CCA bound as a function of the adversary's cost. -/
noncomputable def eps (N : ℕ) (S : ℝ) (q : ℕ) (c : ℝ) (x : ℕ) : ℝ :=
  8 * (N * x * S + (2 * statErr q c x) ^ 2)

theorem statErr_nonneg {q : ℕ} {c : ℝ} (hc : 1 ≤ c) (T : ℕ) : 0 ≤ statErr q c T := by
  unfold statErr
  have : 0 ≤ c ^ 4 * T / q := by positivity
  nlinarith [sq_nonneg c, (show (0 : ℝ) ≤ 1 / q by positivity)]

theorem statErr_mono {q : ℕ} {c : ℝ} (hc : 1 ≤ c) : Monotone (statErr q c) := by
  intro x y hxy
  unfold statErr
  have : c ^ 4 * x / q ≤ c ^ 4 * y / q := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hxy) (by positivity)
  linarith

theorem eps_mono {N : ℕ} {S : ℝ} (hS : 0 ≤ S) {q : ℕ} {c : ℝ} (hc : 1 ≤ c) :
    Monotone (eps N S q c) := by
  intro x y hxy
  unfold eps
  have h1 : (N : ℝ) * x * S ≤ N * y * S := by
    apply mul_le_mul_of_nonneg_right _ hS
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hxy) (Nat.cast_nonneg _)
  have h2 := statErr_mono (q := q) hc hxy
  have h0 := statErr_nonneg (q := q) hc x
  nlinarith

theorem sq_sum_eight_le (y : Fin 8 → ℝ) :
    (∑ i, y i) ^ 2 ≤ 8 * ∑ i, y i ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := y)
  simpa using this

/-- From `2^λ · p ≤ cost B ≤ F · c_A` and `0 ≤ p ≤ 1`: `p² ≤ c_A · F / 2^λ`. -/
theorem sq_le_of_win {k F cB cA : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hh : (2 : ℝ) ^ k * p ≤ cB) (hc : cB ≤ F * cA) : p ^ 2 ≤ cA * (F / 2 ^ k) := by
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hc' : (cB : ℝ) ≤ F * cA := by exact_mod_cast hc
  rw [mul_div_assoc', le_div_iff₀ hk]
  nlinarith

theorem sq_add_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

/-- `(y₁ + ⋯ + y₈)² ≤ 8 Σ yᵢ²` in the shape of `advantage_le`. -/
theorem combine8 {x y1 y2 t1 t2 k1 k2 s1 sT sC P1 P2 P3 P4 : ℝ}
    (h : |x| ≤ (|y1| + |y2|) + (t1 + t2) + (|k1| + |k2|) + |s1| + sT)
    (e1 : y1 ^ 2 ≤ P1) (e2 : y2 ^ 2 ≤ P1) (f1 : t1 ^ 2 ≤ P2) (f2 : t2 ^ 2 ≤ P2)
    (g1 : k1 ^ 2 ≤ P3) (g2 : k2 ^ 2 ≤ P3) (g3 : s1 ^ 2 ≤ P4) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2)
    (hs0 : 0 ≤ sT) (hsC : sT ≤ sC) :
    x ^ 2 ≤ 8 * (2 * P1 + 2 * P2 + 2 * P3 + P4 + sC ^ 2) := by
  have h0 : 0 ≤ (|y1| + |y2|) + (t1 + t2) + (|k1| + |k2|) + |s1| + sT := by positivity
  have hx : x ^ 2 ≤ ((|y1| + |y2|) + (t1 + t2) + (|k1| + |k2|) + |s1| + sT) ^ 2 := by
    nlinarith [abs_nonneg x, sq_abs x]
  have a1 := sq_add_le (|y1| + |y2| + (t1 + t2)) (|k1| + |k2| + (|s1| + sT))
  have a2 := sq_add_le (|y1| + |y2|) (t1 + t2)
  have a3 := sq_add_le (|k1| + |k2|) (|s1| + sT)
  have b1 := sq_add_le |y1| |y2|
  have b2 := sq_add_le t1 t2
  have b3 := sq_add_le |k1| |k2|
  have b4 := sq_add_le |s1| sT
  have hs2 : sT ^ 2 ≤ sC ^ 2 := by nlinarith
  rw [sq_abs] at b1 b3 b4
  rw [sq_abs] at b1 b3
  have e : (|y1| + |y2|) + (t1 + t2) + (|k1| + |k2|) + |s1| + sT =
      (|y1| + |y2| + (t1 + t2)) + (|k1| + |k2| + (|s1| + sT)) := by ring
  rw [e] at hx
  nlinarith

variable (C : Comp)

/-- **The squared 1CCA bound of `E_CS`** from the premises. -/
theorem oneCCA_sq_le (hv : C.P.Valid) {secK zLen : ℕ}
    (hK : C.pK = ElGamal.kdfParams C.P secK zLen)
    (hWD : KDF.WellDefined C.pK C.h) (hlen : C.pC.keyLen = C.pK.zLen)
    (hdig : 2 ^ C.pH.digestLen ≤ C.P.q) (hHWD : TCRHash.WellDefined C.pH C.hH)
    (hM : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a, C.P.elt b]))
    {impl : Impl PKE.sig} {D : PMF ℕ} {st : ℕ → Rest → List Bool}
    (hl : Laws C impl D st) (hD : ∀ a ∈ D.support, a < C.P.q) {c : ℝ} (hc : 1 ≤ c)
    (hDc : ∀ a, D a ≤ ENNReal.ofReal c * uniformZ C.P.q a) {k : ℕ}
    (hddh : DLog.ddh.HardAt C.P k) (htcr : TCRHash.TargetCollisionResistant C.pH C.hH)
    (hkdf : KDF.SecureKDF C.pK C.h) (hs : AE.OneCCASecure C.pC C.e) (N : ℕ) (B : Machine 2)
    (Bd Bk : Bool → Machine) (Bt : Bool → Machine 1) (Bs : Machine 2)
    (hBd : ∀ b, DDHLaw C b B D (Bd b)) (hBt : ∀ b, TCRLaw C b B D (Bt b))
    (hBk : ∀ b, KDFLaw C b B D (Bk b)) (hBs : CipherLaw C B D Bs)
    (cBd : ∀ b, (Bd b).cost ≤ N * B.cost) (cBt : ∀ b, (Bt b).cost ≤ N * B.cost)
    (cBk : ∀ b, (Bk b).cost ≤ N * B.cost) (cBs : Bs.cost ≤ N * B.cost) :
    (outputsOne (PKE.ccaExp C.p impl true false B) - outputsOne (PKE.ccaExp C.p impl true true B)) ^ 2
      ≤ eps N (2 / 2 ^ k + 2 / 2 ^ C.pH.secBits + 2 / 2 ^ C.pK.secBits + 1 / 2 ^ C.pC.secBits)
          C.P.q c B.cost := by
  have h := advantage_le C hv hK hWD hlen hl hD hc hDc (rejectBound_holds C hv hdig hHWD hM)
    (hideClose_holds C hv) B Bd Bk Bt Bs hBd hBt hBk hBs
  have e1 := ElGamal.sq_le_of_hard (hddh (Bd false)) (cBd false)
  have e2 := ElGamal.sq_le_of_hard (hddh (Bd true)) (cBd true)
  have pt : ∀ b, 0 ≤ prob (TCRHash.tcrExp C.pH C.hH (Bt b)) (fun w => w = true) ∧
      prob (TCRHash.tcrExp C.pH C.hH (Bt b)) (fun w => w = true) ≤ 1 := fun b =>
    ⟨ENNReal.toReal_nonneg, by
      have := ENNReal.toReal_mono ENNReal.one_ne_top
        (PKE.outer_le_one' (TCRHash.tcrExp C.pH C.hH (Bt b)) {w | w = true})
      simpa [prob] using this⟩
  have f1 := sq_le_of_win (pt false).1 (pt false).2 (htcr (Bt false)) (cBt false)
  have f2 := sq_le_of_win (pt true).1 (pt true).2 (htcr (Bt true)) (cBt true)
  have g1 := ElGamal.sq_le_of_hard (hkdf (Bk false)) (cBk false)
  have g2 := ElGamal.sq_le_of_hard (hkdf (Bk true)) (cBk true)
  have g3 := ElGamal.sq_le_of_hard (hs Bs) cBs
  have hst := statErr_mono (q := C.P.q) hc (show B.time ≤ B.cost by unfold Machine.cost; omega)
  have hst0 := statErr_nonneg (q := C.P.q) hc B.time
  have := combine8 h e1 e2 f1 f2 g1 g2 g3 (pt false).1 (pt true).1
    (by linarith : 0 ≤ 2 * statErr C.P.q c B.time) (by linarith : 2 * statErr C.P.q c B.time ≤
      2 * statErr C.P.q c B.cost)
  unfold eps
  refine this.trans (le_of_eq ?_)
  ring

theorem real_cond {a b M : ℕ} (h : 2 ^ a * M ≤ 2 ^ b) : (2 : ℝ) ^ a * M ≤ 2 ^ b := by
  exact_mod_cast h

/-- The hardness part: `2^λ c'² · 8 N (F c') S ≤ c'/2`. -/
theorem part_hard {L c' N F M S : ℝ} (hL : 0 < L) (hc0 : 0 ≤ c') (hc' : c' < L) (hN : 0 ≤ N)
    (hF : 0 ≤ F) (hS0 : 0 ≤ S) (hNF : N * F ≤ M) (hSM : L ^ 3 * (M * S) ≤ 1 / 16) :
    L * (c' ^ 2 * (8 * (N * (F * c') * S))) ≤ c' / 2 := by
  have hc2 : c' ^ 2 ≤ L ^ 2 := by nlinarith
  have hNFS : N * F * S ≤ M * S := mul_le_mul_of_nonneg_right hNF hS0
  have hp : 0 ≤ N * F * S := by positivity
  calc L * (c' ^ 2 * (8 * (N * (F * c') * S))) = 8 * c' * (L * c' ^ 2 * (N * F * S)) := by ring
    _ ≤ 8 * c' * (L * L ^ 2 * (M * S)) := by gcongr
    _ = 8 * c' * (L ^ 3 * (M * S)) := by ring
    _ ≤ 8 * c' * (1 / 16) := by gcongr
    _ = c' / 2 := by ring

/-- The statistical part: `2^λ c'² · 8 (2 e)² ≤ c'/2` for `0 ≤ e ≤ 1/(16 L)`. -/
theorem part_stat {L c' e : ℝ} (hL : 0 < L) (hc0 : 0 ≤ c') (hc' : c' < L) (he0 : 0 ≤ e)
    (he : e ≤ 1 / (16 * L)) : L * (c' ^ 2 * (8 * (2 * e) ^ 2)) ≤ c' / 2 := by
  have h16 : e * (16 * L) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at he
  have hLe : L * e ≤ 1 / 16 := by linarith
  have hce : c' * e ≤ 1 / 16 := by nlinarith
  calc L * (c' ^ 2 * (8 * (2 * e) ^ 2)) = 32 * c' * ((L * e) * (c' * e)) := by ring
    _ ≤ 32 * c' * ((1 / 16) * (1 / 16)) := by
        gcongr
    _ ≤ c' / 2 := by nlinarith

theorem stat_le {L η q F c' M : ℝ} (hL : 1 ≤ L) (hη0 : 0 ≤ η) (hη : L * 256 * η ≤ 1)
    (hq : L ^ 2 * 512 * M ≤ q) (hM : 1 ≤ M) (hF0 : 0 ≤ F) (hF : F ≤ M) (hc0 : 0 ≤ c')
    (hc' : c' < L) :
    8 * (1 + η - 1) + 2 * (1 / q) + (1 + η) ^ 4 * (F * c') / q + 2 * ((1 + η) ^ 2 - 1) ≤
      1 / (16 * L) := by
  have hL0 : 0 < L := by linarith
  have hqpos : 0 < q := by nlinarith [pow_pos hL0 2]
  have hη1 : η ≤ 1 / 256 := by nlinarith
  have hc4 : (1 + η) ^ 4 ≤ 2 := by
    have : (1 + η) ^ 4 ≤ (1 + 1 / 256) ^ 4 := by gcongr
    linarith [show ((1 : ℝ) + 1 / 256) ^ 4 ≤ 2 by norm_num]
  have hηL : η ≤ 1 / (256 * L) := by rw [le_div_iff₀ (by positivity)]; linarith
  have q1 : 2 * (1 / q) ≤ 1 / (256 * L) := by
    rw [show 2 * (1 / q) = 2 / q by ring, div_le_div_iff₀ hqpos (by positivity)]
    nlinarith [pow_pos hL0 2]
  have q2 : (1 + η) ^ 4 * (F * c') / q ≤ 1 / (256 * L) := by
    rw [div_le_div_iff₀ hqpos (by positivity)]
    have h1 : F * c' ≤ M * L := mul_le_mul hF hc'.le hc0 (by linarith)
    have h2 : (1 + η) ^ 4 * (F * c') ≤ 2 * (M * L) :=
      mul_le_mul hc4 h1 (by positivity) (by norm_num)
    nlinarith
  have q3 : 8 * (1 + η - 1) + 2 * ((1 + η) ^ 2 - 1) ≤ 14 * (1 / (256 * L)) := by
    have e3 : 8 * (1 + η - 1) + 2 * ((1 + η) ^ 2 - 1) = 12 * η + 2 * η ^ 2 := by ring
    rw [e3]
    have : η ^ 2 ≤ η := by nlinarith
    linarith
  have e4 : 14 * (1 / (256 * L)) + 1 / (256 * L) + 1 / (256 * L) = 1 / (16 * L) := by
    rw [one_div, one_div, mul_inv, mul_inv]; ring
  linarith

/-- **The arithmetic of the conditions.** -/
theorem hpar_of_conditions {lam k kT kK kS q t N F M : ℕ} (hNF : N * F ≤ M) (hM1 : 1 ≤ M)
    (hF : F ≤ M)
    (c1 : 2 ^ (3 * lam + 7) * M ≤ 2 ^ k) (c2 : 2 ^ (3 * lam + 7) * M ≤ 2 ^ kT)
    (c3 : 2 ^ (3 * lam + 7) * M ≤ 2 ^ kK) (c4 : 2 ^ (3 * lam + 6) * M ≤ 2 ^ kS)
    (c5 : 2 ^ (lam + 8) * q ≤ 2 ^ t) (c6 : 2 ^ (2 * lam + 9) * M ≤ q) :
    ∀ c' : ℕ, (c' : ℝ) < 2 ^ lam → (2 : ℝ) ^ lam * ((c' : ℝ) ^ 2 *
      eps N (2 / 2 ^ k + 2 / 2 ^ kT + 2 / 2 ^ kK + 1 / 2 ^ kS) q (1 + q / 2 ^ t) (F * c')) ≤ c' := by
  intro c' hc'
  have hLpos : (0 : ℝ) < 2 ^ lam := by positivity
  have hL1 : (1 : ℝ) ≤ 2 ^ lam := one_le_pow₀ (by norm_num)
  have hc0 : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  have rM : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have rNF : (N : ℝ) * F ≤ M := by exact_mod_cast hNF
  have rF : (F : ℝ) ≤ M := by exact_mod_cast hF
  have e3 : ∀ a : ℕ, (2 : ℝ) ^ (3 * lam + a) = (2 ^ lam) ^ 3 * 2 ^ a := fun a => by
    rw [pow_add, mul_comm 3 lam, pow_mul]
  have r1 := real_cond c1
  have r2 := real_cond c2
  have r3 := real_cond c3
  have r4 := real_cond c4
  rw [e3] at r1 r2 r3 r4
  have r5 : (2 : ℝ) ^ lam * 256 * q ≤ 2 ^ t := by
    have : (2 : ℝ) ^ (lam + 8) * q ≤ 2 ^ t := by exact_mod_cast c5
    rw [pow_add] at this
    have h8 : (2 : ℝ) ^ 8 = 256 := by norm_num
    rwa [h8] at this
  have r6 : ((2 : ℝ) ^ lam) ^ 2 * 512 * M ≤ q := by
    have : (2 : ℝ) ^ (2 * lam + 9) * M ≤ q := by exact_mod_cast c6
    rw [pow_add, mul_comm 2 lam, pow_mul] at this
    have h9 : (2 : ℝ) ^ 9 = 512 := by norm_num
    rwa [h9] at this
  have hS0 : (0 : ℝ) ≤ 2 / 2 ^ k + 2 / 2 ^ kT + 2 / 2 ^ kK + 1 / 2 ^ kS := by positivity
  have hSM : ((2 : ℝ) ^ lam) ^ 3 * (M * (2 / 2 ^ k + 2 / 2 ^ kT + 2 / 2 ^ kK + 1 / 2 ^ kS)) ≤
      1 / 16 := by
    have a : ∀ (X : ℝ), 0 < X → ((2 : ℝ) ^ lam) ^ 3 * 2 ^ 7 * M ≤ X →
        ((2 : ℝ) ^ lam) ^ 3 * (M * (2 / X)) ≤ 1 / 64 := fun X hX h => by
      rw [show ((2 : ℝ) ^ lam) ^ 3 * (M * (2 / X)) = (((2 : ℝ) ^ lam) ^ 3 * 2 ^ 7 * M) / X / 64 by
        ring]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 64), div_le_iff₀ hX]; linarith
    have a1 := a (2 ^ k) (by positivity) r1
    have a2 := a (2 ^ kT) (by positivity) r2
    have a3 := a (2 ^ kK) (by positivity) r3
    have a4 : ((2 : ℝ) ^ lam) ^ 3 * (M * (1 / 2 ^ kS)) ≤ 1 / 64 := by
      rw [show ((2 : ℝ) ^ lam) ^ 3 * (M * (1 / 2 ^ kS)) =
        (((2 : ℝ) ^ lam) ^ 3 * 2 ^ 6 * M) / 2 ^ kS / 64 by ring]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 64), div_le_iff₀ (by positivity)]; linarith
    have : ((2 : ℝ) ^ lam) ^ 3 * (M * (2 / 2 ^ k + 2 / 2 ^ kT + 2 / 2 ^ kK + 1 / 2 ^ kS)) =
        ((2 : ℝ) ^ lam) ^ 3 * (M * (2 / 2 ^ k)) + ((2 : ℝ) ^ lam) ^ 3 * (M * (2 / 2 ^ kT)) +
        ((2 : ℝ) ^ lam) ^ 3 * (M * (2 / 2 ^ kK)) + ((2 : ℝ) ^ lam) ^ 3 * (M * (1 / 2 ^ kS)) := by
      ring
    linarith
  have hη0 : (0 : ℝ) ≤ q / 2 ^ t := by positivity
  have hη : (2 : ℝ) ^ lam * 256 * (q / 2 ^ t) ≤ 1 := by
    rw [mul_div_assoc', div_le_one (by positivity)]; linarith
  have hst := stat_le hL1 hη0 hη r6 rM (Nat.cast_nonneg F) rF hc0 hc'
  have hst0 := statErr_nonneg (q := q) (show (1 : ℝ) ≤ 1 + q / 2 ^ t by linarith) (F * c')
  have hstE : statErr q (1 + q / 2 ^ t) (F * c') ≤ 1 / (16 * 2 ^ lam) := by
    unfold statErr; push_cast; exact hst
  have p1 := part_hard hLpos hc0 hc' (Nat.cast_nonneg N) (Nat.cast_nonneg F) hS0 rNF hSM
  have p2 := part_stat hLpos hc0 hc' hst0 hstE
  unfold eps
  have e : (2 : ℝ) ^ lam * ((c' : ℝ) ^ 2 * (8 * ((N : ℝ) * ((F * c' : ℕ) : ℝ) *
      (2 / 2 ^ k + 2 / 2 ^ kT + 2 / 2 ^ kK + 1 / 2 ^ kS) +
      (2 * statErr q (1 + q / 2 ^ t) (F * c')) ^ 2))) =
      (2 : ℝ) ^ lam * ((c' : ℝ) ^ 2 * (8 * (N * (F * c') *
        (2 / 2 ^ k + 2 / 2 ^ kT + 2 / 2 ^ kK + 1 / 2 ^ kS)))) +
      (2 : ℝ) ^ lam * ((c' : ℝ) ^ 2 * (8 * (2 * statErr q (1 + q / 2 ^ t) (F * c')) ^ 2)) := by
    push_cast; ring
  rw [e]
  linarith

/-- **CCA security of `E_CS` with `λ` bits** (Theorems 12.9 and 12.1), given the wrappers of the
proof of Theorem 12.9 (cost factor `N`) and the hybrid adversaries of Theorem 12.1 (cost factor
`F`), for the fair-coin exponent sampler bias `c = 1 + q/2^t`. -/
theorem ccaSecure_of_parts (hv : C.P.Valid) {secK zLen : ℕ}
    (hK : C.pK = ElGamal.kdfParams C.P secK zLen)
    (hWD : KDF.WellDefined C.pK C.h) (hlen : C.pC.keyLen = C.pK.zLen)
    (hdig : 2 ^ C.pH.digestLen ≤ C.P.q) (hHWD : TCRHash.WellDefined C.pH C.hH)
    (hM : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a, C.P.elt b]))
    {impl : Impl PKE.sig} {D : PMF ℕ} {st : ℕ → Rest → List Bool} {t : ℕ}
    (hl : Laws C impl D st) (hD : ∀ a ∈ D.support, a < C.P.q)
    (hDc : ∀ a, D a ≤ ENNReal.ofReal (1 + C.P.q / 2 ^ t) * uniformZ C.P.q a) {k : ℕ}
    (hddh : DLog.ddh.HardAt C.P k) (htcr : TCRHash.TargetCollisionResistant C.pH C.hH)
    (hkdf : KDF.SecureKDF C.pK C.h) (hs : AE.OneCCASecure C.pC C.e) {N F M : ℕ}
    (hNF : N * F ≤ M) (hM1 : 1 ≤ M) (hF : F ≤ M)
    (c1 : 2 ^ (3 * C.p.secBits + 7) * M ≤ 2 ^ k)
    (c2 : 2 ^ (3 * C.p.secBits + 7) * M ≤ 2 ^ C.pH.secBits)
    (c3 : 2 ^ (3 * C.p.secBits + 7) * M ≤ 2 ^ C.pK.secBits)
    (c4 : 2 ^ (3 * C.p.secBits + 6) * M ≤ 2 ^ C.pC.secBits)
    (c5 : 2 ^ (C.p.secBits + 8) * C.P.q ≤ 2 ^ t) (c6 : 2 ^ (2 * C.p.secBits + 9) * M ≤ C.P.q)
    (hred : ∀ B : Machine 2, ∃ (Bd Bk : Bool → Machine) (Bt : Bool → Machine 1) (Bs : Machine 2),
      (∀ b, DDHLaw C b B D (Bd b)) ∧ (∀ b, TCRLaw C b B D (Bt b)) ∧
      (∀ b, KDFLaw C b B D (Bk b)) ∧ CipherLaw C B D Bs ∧
      (∀ b, (Bd b).cost ≤ N * B.cost) ∧ (∀ b, (Bt b).cost ≤ N * B.cost) ∧
      (∀ b, (Bk b).cost ≤ N * B.cost) ∧ Bs.cost ≤ N * B.cost)
    (hhyb : ∀ A : Machine 2, ∀ j < A.time, ∃ B : Machine 2, PKE.HybLaw C.p impl A j B ∧
      B.cost ≤ F * A.cost) :
    PKE.CCASecure C.p impl := by
  have hc : (1 : ℝ) ≤ 1 + C.P.q / 2 ^ t := by
    have : (0 : ℝ) ≤ C.P.q / 2 ^ t := by positivity
    linarith
  have hS0 : (0 : ℝ) ≤ 2 / 2 ^ k + 2 / 2 ^ C.pH.secBits + 2 / 2 ^ C.pK.secBits +
      1 / 2 ^ C.pC.secBits := by positivity
  refine PKE.ccaSecure_of_hybrid C.p impl _ (eps_mono hS0 hc) F (fun B => ?_) hhyb
    (hpar_of_conditions hNF hM1 hF c1 c2 c3 c4 c5 c6)
  obtain ⟨Bd, Bk, Bt, Bs, hBd, hBt, hBk, hBs, cBd, cBt, cBk, cBs⟩ := hred B
  exact oneCCA_sq_le C hv hK hWD hlen hdig hHWD hM hl hD hc hDc hddh htcr hkdf hs N B Bd Bk Bt Bs
    hBd hBt hBk hBs cBd cBt cBk cBs

/-- The size parameter of `E_CS`'s machines (as in `machines_exist` and `reductions_exist`). -/
def sizeCS (t : ℕ) : ℕ :=
  C.P.width + t + C.p.secBits + (encFinset C.p.msgLens).length + C.pH.keyLen +
    C.pH.digestLen + (TCRHash.paramsWord C.pH).length + (KDF.paramsWord C.pK).length +
    (Cipher.paramsWord C.pC).length + C.ctLen + TCRHash.cost C.hH + KDF.cost C.h +
    AE.cost C.e + 1

theorem poly_le {S X K e d : ℕ} (hS : 1 ≤ S) (hX : X ≤ K) (he : e ≤ d) :
    X * S ^ e ≤ K * S ^ d :=
  Nat.mul_le_mul hX (Nat.pow_le_pow_right hS he)

end CramerShoup

end Foundations
