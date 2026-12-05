import Definitions.Def_Foundations_Impl_SchnorrID_Rewind

/-!
# Schnorr's identification protocol is secure against direct attacks under DL (Theorem 19.1)

Boneh–Shoup (v0.6), Theorem 19.1 (p. 757): if `A` impersonates with advantage `ε` in a direct
attack (Attack Game 18.1), the DL adversary `B` that rewinds `A` once has advantage
`ε' ≥ ε² − ε/N` (19.1), so `ε ≤ 1/N + √ε'` (19.2), `N = |C| = 2^ℓ`.

## The reduction, and what is open

`RewindReduction P p ℓ impl K e` is the **machine part** of the proof: for every impersonator
`A : Machine 3` there is a DL attacker `B : Machine` (on the instance word `P.elt α`) with
`cost B ≤ K · cost A · (w + ℓ + 1)^e` (`w = P.width`) whose output law dominates, at every word,
the output law of the forked experiment `forkOut` (`Def_Foundations_Impl_SchnorrID_Rewind`): `B`
draws the coins of `A` up to its commitment, plays the challenger (`odir`; the challenge
`c ←R {0,1}^ℓ` and the check `g^{α_z} = u_t u^c` in `Z_p`), replays `A` from the same point with
`c'`, and computes `Δα/Δc` in `Z_q`. Its existence is the theorem node
`Foundations.SchnorrID.rewind_machine` (open). The constant `K` absorbs the description length of a
machine embedding `A`'s transition table with a constant number of extra tapes (a factor `3^{O(1)}`)
and the twice-replayed clock; the factor `(w + ℓ + 1)^e` the control states of the Schnorr
arithmetic, which multiply `3^{tapes}` in the description length (hence a product, not a sum).

## What is proved (`secure_of_reduction`, `spec_of_laws`)

From `Laws`, `RewindReduction` with `(K, e)` and `DL` with `k` bits at `P`, every impersonator `A`
of cost `C` wins with probability `ε ≤ C / 2^λ` provided

* `q ≤ 2^t` (the fair-coin key sampler costs a factor `1 + q/2^t ≤ 2`, `prob_exp_le`),
* `2λ + 3 ≤ ℓ` (the `ε/N` term of the rewinding lemma),
* `2^{2λ+3} · K · (w + ℓ + 1)^e ≤ 2^k` (the DL term).

The derivation (`bits_arith`): `ε_u² − ε_u/2^ℓ ≤ ε' ≤ K C Y/2^k` (`rewinding_bound`, DL), hence
`(2^{λ+1} ε_u)² ≤ C²`. **The loss is a square root**: `λ ≈ (k − log₂ K − e log₂(w + ℓ + 1))/2 − 2`
and `λ ≤ (ℓ − 3)/2`; this is the "very loose" reduction the book remarks on (p. 758).

The submission (`submission`) has no premise for correctness and the premise `(dl, P, k)`
(`DLHash.dlPremise`) for security.
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo DLog NumberKit Schnorr
open scoped ENNReal

/-- **The machine part of the proof of Theorem 19.1**: every impersonator `A` has a DL attacker
`B` of cost at most `K · cost A · (w + ℓ + 1)^e` whose output law dominates, on every word, that
of the forked experiment on the instance `g^α` (for every `α ∈ Z_q`). -/
def RewindReduction (P : ZpParams) (p : ID.Params) (ℓ : ℕ) (impl : Impl ID.sig) (K e : ℕ) :
    Prop :=
  ∀ A : Machine 3, ∃ B : Machine, B.cost ≤ K * A.cost * (P.width + ℓ + 1) ^ e ∧
    ∀ α, α < P.q → ∀ w, forkOut P p ℓ impl A α (some w) ≤ B.run (P.elt α) w

/-- The arithmetic of the bits (proof of (19.2) with the costs). -/
theorem bits_arith {C K Y e ε g Bc L k2 l2 : ℝ} (hC : 1 ≤ C) (hK : 0 ≤ K) (hY : 0 ≤ Y)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hε : ε ≤ 2 * e) (hL : 0 < L) (hk2 : 0 < k2) (hl2 : 0 < l2)
    (hrew : e ^ 2 - e / l2 ≤ g) (hdl : k2 * g ≤ Bc) (hB : Bc ≤ K * C * Y)
    (hpk : 8 * L ^ 2 * (K * Y) ≤ k2) (hpl : 8 * L ^ 2 ≤ l2) : L * ε ≤ C := by
  have hL2 : 0 < 8 * L ^ 2 := by positivity
  -- `8 L² e/l2 ≤ 1`
  have h1 : 8 * L ^ 2 * (e / l2) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hl2]
    nlinarith
  -- `8 L² g ≤ C²`
  have hCC : C ≤ C ^ 2 := by nlinarith
  have h2 : k2 * (8 * L ^ 2 * g) ≤ k2 * C ^ 2 := by
    have : k2 * (8 * L ^ 2 * g) ≤ 8 * L ^ 2 * (K * C * Y) := by nlinarith
    have h3 : 8 * L ^ 2 * (K * C * Y) ≤ 8 * L ^ 2 * (K * Y) * C ^ 2 := by
      have hKY : 0 ≤ K * Y := mul_nonneg hK hY
      have : K * C * Y ≤ K * Y * C ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have h4 : 8 * L ^ 2 * g ≤ C ^ 2 := le_of_mul_le_mul_left h2 hk2
  -- `8 L² e² ≤ C² + 1 ≤ 2 C²`
  have h5 : 8 * L ^ 2 * e ^ 2 ≤ 2 * C ^ 2 := by nlinarith
  have h6 : (2 * L * e) ^ 2 ≤ C ^ 2 := by nlinarith
  have h7 : 2 * L * e ≤ C := by
    exact (pow_le_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).mp h6
  nlinarith

variable {P : ZpParams} {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}

/-- The DL gain of `B`, as an expectation over `α ←R Z_q`. -/
theorem gain_eq (B : Machine) :
    (DLog.dl.problem P).gain B = (∑' α, uniformZ P.q α *
      (B.run (P.elt α)).toOuterMeasure
        {w | ∃ β : P.desc.Exp, P.desc.elt β.val = P.desc.elt α ∧ w = P.desc.encScalar β.val}).toReal := by
  change B.solveProb (P.desc.dlLaw) = _
  rw [solveProb_eq, GroupDesc.dlLaw, tsum_map_mul]
  rfl

/-- **Theorem 19.1 (with the machine part as a hypothesis)**, with `λ` bits for any `λ`. -/
theorem winBits_of_reduction (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hqt : P.q ≤ 2 ^ t)
    (hl : Laws P p ℓ t impl) {K e k : ℕ} (hred : RewindReduction P p ℓ impl K e)
    (hk : DLog.dl.HardAt P k) (lam : ℕ) (hlam : 2 * lam + 3 ≤ ℓ)
    (hpar : 2 ^ (2 * lam + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k) (A : Machine 3) :
    WinBits lam A.cost (prob (ID.exp p impl ID.Attack.direct A) fun r => r.2.won = true) := by
  obtain ⟨B, hBc, hB⟩ := hred A
  have hq : 1 ≤ P.q := hv.2.1.one_lt.le
  set eU := ∑' α, uniformZ P.q α * winAt P p impl A α with heU
  set fU := ∑' α, uniformZ P.q α * forkOut P p ℓ impl A α (some (sc P α)) with hfU
  have heU1 : eU ≤ 1 := (ENNReal.tsum_le_tsum fun α =>
    mul_le_of_le_one_right' (DLHash.toOM_le_one _ _)).trans_eq (PMF.tsum_coe _)
  have hfg : fU.toReal ≤ (DLog.dl.problem P).gain B := by
    rw [gain_eq]
    have hfin : ∑' α, uniformZ P.q α * (B.run (P.elt α)).toOuterMeasure
        {w | ∃ β : P.desc.Exp, P.desc.elt β.val = P.desc.elt α ∧ w = P.desc.encScalar β.val} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.tsum_le_tsum fun α =>
        mul_le_of_le_one_right' (DLHash.toOM_le_one _ _)).trans_eq (PMF.tsum_coe _))
    refine ENNReal.toReal_mono hfin (ENNReal.tsum_le_tsum fun α => ?_)
    by_cases hα : α < P.q
    · gcongr
      refine (hB α hα _).trans ?_
      rw [← PMF.toOuterMeasure_apply_singleton]
      refine PMF.toOuterMeasure_mono _ fun w ⟨hw, _⟩ => ?_
      rw [Set.mem_singleton_iff] at hw
      exact ⟨⟨α, by change α < P.q - 1 + 1; omega⟩, rfl, hw⟩
    · rw [uniformZ_apply hq, if_neg hα, zero_mul, zero_mul]
  have hrew := rewinding_bound hv hcq hl A
  have hexp := prob_exp_le hv hl A
  have hdl := hk B
  have hδ : (1 + (P.q : ℝ) / 2 ^ t) ≤ 2 := by
    have : (P.q : ℝ) / 2 ^ t ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hqt
    linarith
  have he0 : 0 ≤ eU.toReal := ENNReal.toReal_nonneg
  have he1 : eU.toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top heU1; simpa using this
  have hε : prob (ID.exp p impl ID.Attack.direct A) (fun r => r.2.won = true) ≤ 2 * eU.toReal :=
    hexp.trans (mul_le_mul_of_nonneg_right hδ he0)
  have hC : (1 : ℝ) ≤ A.cost := by exact_mod_cast A.one_le_cost
  have hBc' : (B.cost : ℝ) ≤ K * A.cost * ((P.width + ℓ + 1) ^ e : ℕ) := by exact_mod_cast hBc
  have hpar' : 8 * ((2 : ℝ) ^ lam) ^ 2 * (K * ((P.width + ℓ + 1) ^ e : ℕ)) ≤ 2 ^ k := by
    have : ((2 ^ (2 * lam + 3) * K * (P.width + ℓ + 1) ^ e : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) :=
      by exact_mod_cast hpar
    push_cast at this
    calc 8 * ((2 : ℝ) ^ lam) ^ 2 * (K * ((P.width + ℓ + 1) ^ e : ℕ))
        = 2 ^ (2 * lam + 3) * K * (((P.width + ℓ + 1 : ℕ) : ℝ) ^ e) := by
          push_cast; ring
      _ ≤ 2 ^ k := by push_cast at this ⊢; linarith
  have hpl : 8 * ((2 : ℝ) ^ lam) ^ 2 ≤ 2 ^ ℓ := by
    calc 8 * ((2 : ℝ) ^ lam) ^ 2 = 2 ^ (2 * lam + 3) := by ring
      _ ≤ 2 ^ ℓ := pow_le_pow_right₀ (by norm_num) hlam
  unfold WinBits
  rw [mul_comm]
  have := bits_arith (C := A.cost) (K := K) (Y := ((P.width + ℓ + 1) ^ e : ℕ)) (L := 2 ^ lam)
    (k2 := 2 ^ k) (l2 := 2 ^ ℓ) hC (by positivity) (by positivity) he0 he1 hε (by positivity)
    (by positivity) (by positivity) (hrew.trans hfg) hdl hBc' hpar' hpl
  linarith

/-- **Theorem 19.1 (with the machine part as a hypothesis)**: security against direct attacks
with `λ` bits. -/
theorem secure_of_reduction (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hqt : P.q ≤ 2 ^ t)
    (hl : Laws P p ℓ t impl) {K e k : ℕ} (hred : RewindReduction P p ℓ impl K e)
    (hk : DLog.dl.HardAt P k) (hlam : 2 * p.secBits + 3 ≤ ℓ)
    (hpar : 2 ^ (2 * p.secBits + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k) :
    ID.Secure p impl ID.Attack.direct := fun A =>
  winBits_of_reduction hv hcq hqt hl hred hk p.secBits hlam hpar A

/-! ### Submissions -/

/-- A submission for `IDDirect p` over the DL registry: no premise for correctness, the premise
`(dl, P, k)` for security. -/
noncomputable def submission (P : ZpParams) (p : ID.Params) (impl : Impl ID.sig) (N k : ℕ) :
    Submission (IDDirect p) DLHash.dlRegistry where
  impl := impl
  deps := fun i : Fin 2 => if i = 0 then [] else [DLHash.dlPremise P k]
  N := N

/-- **`Spec` for every implementation with Schnorr's laws, given the rewinding reduction**:
correct, and secure against direct attacks with `λ` bits when DL has `k` bits at `P`. -/
theorem spec_of_laws (P : ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig) (N k K e : ℕ)
    (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hqt : P.q ≤ 2 ^ t) (hl : Laws P p ℓ t impl)
    (hred : RewindReduction P p ℓ impl K e) (hlam : 2 * p.secBits + 3 ≤ ℓ)
    (hpar : 2 ^ (2 * p.secBits + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k)
    (hcost : ID.cost impl ≤ N) :
    Spec (IDDirect p) DLHash.dlRegistry (submission P p impl N k) := by
  refine ⟨fun (i : Fin 2) hi => ?_, hcost⟩
  show (if i = 0 then ID.Correct p impl else ID.Secure p impl ID.Attack.direct)
  split_ifs with h0
  · exact correct_of_laws hv hl
  · have hd : DLHash.dlPremise P k ∈ (submission P p impl N k).deps i := by
      simp [submission, h0]
    have hk : DLog.dl.HardAt P k := hi _ hd
    exact secure_of_reduction hv hcq hqt hl hred hk hlam hpar

end SchnorrID
end Foundations
