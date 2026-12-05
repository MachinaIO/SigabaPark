import Definitions.Def_Foundations_Impl_SchnorrIDC_Spec

/-!
# Schnorr identification, eavesdropping: a simulator wrapper that may read its input

Boneh–Shoup (v0.6), Theorems 19.3–19.5 (pp. 760–762), under the satisfiable laws `LawsC`
(`Def_Foundations_Impl_SchnorrIDC`, `Def_Foundations_Impl_SchnorrIDC_Spec`).

**Why a new wrapper bound.** `SimWrapper P p ℓ t impl K e` (`Def_Foundations_Impl_SchnorrID_Eav`)
asks for a direct impersonator `B : Machine 3` of cost at most `K · cost A · (w + ℓ + t + 1)^e`.
The polynomial does not contain `λ = p.secBits`, but `B`'s input is
`encodeTuple [paramsWord p, vk]` with `paramsWord p = encodeTuple [unary λ]`: the verification
key `vk` lies behind a prefix of at least `λ` cells, so a machine whose clock is below `λ` never
reads it, and its run (and its view of the direct challenger, whose challenges are uniform and
independent of `α` under `LawsC.verify1`) does not depend on `α`. Such a `B` cannot produce the
simulated transcripts `simTr` (which depend on `y = g^α`). Concretely, in a small group (e.g.
`p = 11`, `q = 5`, `ℓ = 1`), the eavesdropper `A` that fetches `m` transcripts, takes one
`(u_t, c, z)` with `c ≠ 0`, recovers `α` by a hard-wired search over `Z_q` from
`g^z = u_t · y^c`, and then impersonates honestly, wins against `osim` with probability at least
`1 - 2^{-m}` at every `α`, at a cost that does not depend on `λ`; every `α`-independent
impersonator wins with probability at most `2^{-ℓ} + 1/q` on average over `α` (a commitment `u`
and a response `z` match a challenge `c' ≠ 0` for at most one `α`). Taking
`λ > K · cost A · (w + ℓ + t + 1)^e` (the honest machines of `implI` exist for every `λ`,
`Def_Foundations_SchnorrIDC_Machines`), the open node `Foundations.SchnorrID.sim_wrapperC` is
therefore expected to be **false** for every `K, e`. The honest algorithms themselves pay for
reading the parameters (their cost bound `costCI · (w + t + ℓ + λ + 1)^dI` contains `λ`).

**The repair.** `SimWrapperL P p ℓ t impl K e`: the same law condition, with the cost bound
`K · cost A · (w + ℓ + t + λ + 1)^e`. It is implied by `SimWrapper` (`simWrapperL_of_simWrapper`).

**Results.**

* `eav_secure_of_wrap`: eavesdropping security with `λ` bits from `RewindReductionC` (`K, e`) and
  any wrapper with a multiplicative cost factor `M` (`cost B ≤ M · cost A`), under
  `2λ_d + 3 ≤ ℓ`, `2^{2λ_d+3} K (w + ℓ + 1)^e ≤ 2^k`, `2^{λ+1} M ≤ 2^{λ_d}` and
  `q · 2^{λ+1} ≤ 2^t`;
* `eav_secureL`, **`spec_eav_of_lawsL`**: the same with `SimWrapperL` (`K', e'`), i.e.
  `M = K' (w + ℓ + t + λ + 1)^{e'}`.
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo DLog NumberKit Schnorr Cslib
open scoped ENNReal

/-- **The machine part of Theorem 19.3, with the parameters in the cost polynomial**: every
eavesdropper `A` has a direct impersonator `B` of cost at most `K · cost A · (w + ℓ + t + λ + 1)^e`
that wins, on every `vk = g^α`, at least as often as `A` against the challenger answering
transcripts with `simTr`. -/
def SimWrapperL (P : ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig) (K e : ℕ) : Prop :=
  ∀ A : Machine 4, ∃ B : Machine 3, B.cost ≤ K * A.cost * (P.width + ℓ + t + p.secBits + 1) ^ e ∧
    ∀ α, α < P.q →
      (ProbOracleComp.runWith (osim P p ℓ t impl α) (progOf4 p A (vkOf P α)) {}).toOuterMeasure
        {x | x.2.won = true} ≤ winAt P p impl B α

variable {P : ZpParams} {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}

/-- `SimWrapper` implies `SimWrapperL` (the polynomial base only grows). -/
theorem simWrapperL_of_simWrapper {K e : ℕ} (h : SimWrapper P p ℓ t impl K e) :
    SimWrapperL P p ℓ t impl K e := by
  intro A
  obtain ⟨B, hBc, hB⟩ := h A
  refine ⟨B, hBc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e)), hB⟩

/-- **Theorems 19.3–19.5 with a wrapper of cost factor `M`**: security against eavesdropping
with `λ` bits. -/
theorem eav_secure_of_wrap (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hqt : P.q ≤ 2 ^ t)
    (hl : LawsC P p ℓ t impl) {K e M k : ℕ} (hred : RewindReductionC P p ℓ impl K e)
    (hsim : ∀ A : Machine 4, ∃ B : Machine 3, B.cost ≤ M * A.cost ∧
      ∀ α, α < P.q →
        (ProbOracleComp.runWith (osim P p ℓ t impl α) (progOf4 p A (vkOf P α)) {}).toOuterMeasure
          {x | x.2.won = true} ≤ winAt P p impl B α)
    (hk : DLog.dl.HardAt P k) (lamD : ℕ)
    (hlamD : 2 * lamD + 3 ≤ ℓ) (hpar : 2 ^ (2 * lamD + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k)
    (hpar' : 2 ^ (p.secBits + 1) * M ≤ 2 ^ lamD)
    (hqt' : P.q * 2 ^ (p.secBits + 1) ≤ 2 ^ t) :
    ID.Secure p impl ID.Attack.eavesdropping := by
  intro A
  obtain ⟨B, hBc, hB⟩ := hsim A
  have hdir := winBits_of_reductionC hv hcq hqt hl hred hk lamD hlamD hpar B
  have eB : prob (ID.exp p impl ID.Attack.direct B) (fun r => r.2.won = true) =
      (∑' α, expSampler P.q t α * winAt P p impl B α).toReal := by
    unfold ID.exp
    rw [prob_bind_eq, hl.gen, tsum_map_mul]
    rfl
  have eA : prob (ID.exp p impl ID.Attack.eavesdropping A) (fun r => r.2.won = true) =
      (∑' α, expSampler P.q t α * (ProbOracleComp.runWith (oeav p impl (vkOf P α) (sc P α))
        (progOf4 p A (vkOf P α)) {}).toOuterMeasure {x | x.2.won = true}).toReal := by
    unfold ID.exp
    rw [prob_bind_eq, hl.gen, tsum_map_mul]
    rfl
  set δ : ℝ≥0∞ := A.time * ((P.q : ℝ≥0∞) / 2 ^ t)
  have hle : ∑' α, expSampler P.q t α * (ProbOracleComp.runWith (oeav p impl (vkOf P α) (sc P α))
        (progOf4 p A (vkOf P α)) {}).toOuterMeasure {x | x.2.won = true} ≤
      ∑' α, expSampler P.q t α * winAt P p impl B α + δ := by
    rw [← Split.tsum_mul_add_const]
    refine ENNReal.tsum_le_tsum fun α => ?_
    by_cases hα : α ∈ (expSampler P.q t).support
    · have hαq := lt_of_mem_support_expSampler hv.2.1.pos hα
      gcongr
      exact (winE_leC hv hl A hαq).trans (by gcongr; exact hB α hαq)
    · rw [PMF.mem_support_iff, not_not] at hα
      simp [hα]
  have hfinB : ∑' α, expSampler P.q t α * winAt P p impl B α ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Split.tsum_mul_le_one _ _ fun _ => DLHash.toOM_le_one _ _)
  have hδ : δ.toReal = A.time * (P.q / 2 ^ t) := by
    simp only [δ, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_div,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have hδfin : δ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_ne_zero _ two_ne_zero))
  have hε : prob (ID.exp p impl ID.Attack.eavesdropping A) (fun r => r.2.won = true) ≤
      prob (ID.exp p impl ID.Attack.direct B) (fun r => r.2.won = true) + A.time * (P.q / 2 ^ t) := by
    rw [eA, eB, ← hδ, ← ENNReal.toReal_add hfinB hδfin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinB, hδfin⟩) hle
  unfold WinBits at hdir ⊢
  have htime : (A.time : ℝ) ≤ A.cost := by
    have : A.time ≤ A.cost := Nat.le_add_right _ _
    exact_mod_cast this
  have hBc' : (B.cost : ℝ) ≤ M * A.cost := by exact_mod_cast hBc
  have hpar'' : (2 : ℝ) ^ (p.secBits + 1) * M ≤ 2 ^ lamD := by exact_mod_cast hpar'
  have hqt'' : (P.q : ℝ) * 2 ^ (p.secBits + 1) ≤ 2 ^ t := by exact_mod_cast hqt'
  set L := (2 : ℝ) ^ p.secBits
  set ε := prob (ID.exp p impl ID.Attack.eavesdropping A) (fun r => r.2.won = true)
  set εB := prob (ID.exp p impl ID.Attack.direct B) (fun r => r.2.won = true)
  have hL : 0 < L := by positivity
  have h2d : (0 : ℝ) < 2 ^ lamD := by positivity
  have h2t : (0 : ℝ) < 2 ^ t := by positivity
  have e2 : (2 : ℝ) ^ (p.secBits + 1) = 2 * L := by rw [pow_succ]; ring
  have h1 : L * εB ≤ A.cost / 2 := by
    have hdir' : (2 : ℝ) ^ lamD * εB ≤ B.cost := hdir
    have : (2 : ℝ) ^ lamD * (L * εB) ≤ 2 ^ lamD * (A.cost / 2) := by
      rw [e2] at hpar''
      calc (2 : ℝ) ^ lamD * (L * εB) = L * (2 ^ lamD * εB) := by ring
        _ ≤ L * (M * A.cost) := by
            exact mul_le_mul_of_nonneg_left (hdir'.trans hBc') hL.le
        _ = (2 * L * M) * (A.cost / 2) := by ring
        _ ≤ 2 ^ lamD * (A.cost / 2) := by gcongr
    exact le_of_mul_le_mul_left this h2d
  have h2 : L * (A.time * (P.q / 2 ^ t)) ≤ A.cost / 2 := by
    rw [e2] at hqt''
    rw [show L * (A.time * (P.q / 2 ^ t)) = A.time * (L * P.q / 2 ^ t) by ring]
    have : L * P.q / 2 ^ t ≤ 1 / 2 := by
      rw [div_le_iff₀ h2t]; nlinarith
    calc (A.time : ℝ) * (L * P.q / 2 ^ t) ≤ A.cost * (1 / 2) := by
          gcongr
      _ = A.cost / 2 := by ring
  calc L * ε ≤ L * (εB + A.time * (P.q / 2 ^ t)) := by gcongr
    _ = L * εB + L * (A.time * (P.q / 2 ^ t)) := by ring
    _ ≤ A.cost / 2 + A.cost / 2 := add_le_add h1 h2
    _ = A.cost := by ring

/-- **Theorems 19.3–19.5 with `SimWrapperL`**: security against eavesdropping with `λ` bits. -/
theorem eav_secureL (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hqt : P.q ≤ 2 ^ t)
    (hl : LawsC P p ℓ t impl) {K e K' e' k : ℕ} (hred : RewindReductionC P p ℓ impl K e)
    (hsim : SimWrapperL P p ℓ t impl K' e') (hk : DLog.dl.HardAt P k) (lamD : ℕ)
    (hlamD : 2 * lamD + 3 ≤ ℓ) (hpar : 2 ^ (2 * lamD + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k)
    (hpar' : 2 ^ (p.secBits + 1) * K' * (P.width + ℓ + t + p.secBits + 1) ^ e' ≤ 2 ^ lamD)
    (hqt' : P.q * 2 ^ (p.secBits + 1) ≤ 2 ^ t) :
    ID.Secure p impl ID.Attack.eavesdropping := by
  refine eav_secure_of_wrap hv hcq hqt hl hred (M := K' * (P.width + ℓ + t + p.secBits + 1) ^ e')
    (fun A => ?_) hk lamD hlamD hpar (by rw [← mul_assoc]; exact hpar') hqt'
  obtain ⟨B, hBc, hB⟩ := hsim A
  refine ⟨B, hBc.trans (le_of_eq (by ring)), hB⟩

/-- **`Spec` of `IDEavesdrop p`** from the laws, `RewindReductionC` and `SimWrapperL`. -/
theorem spec_eav_of_lawsL (P : ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig)
    (N k K e K' e' lamD : ℕ) (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hqt : P.q ≤ 2 ^ t)
    (hl : LawsC P p ℓ t impl) (hred : RewindReductionC P p ℓ impl K e)
    (hsim : SimWrapperL P p ℓ t impl K' e') (hlamD : 2 * lamD + 3 ≤ ℓ)
    (hpar : 2 ^ (2 * lamD + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k)
    (hpar' : 2 ^ (p.secBits + 1) * K' * (P.width + ℓ + t + p.secBits + 1) ^ e' ≤ 2 ^ lamD)
    (hqt' : P.q * 2 ^ (p.secBits + 1) ≤ 2 ^ t) (hcost : ID.cost impl ≤ N) :
    Spec (IDEavesdrop p) DLHash.dlRegistry (submissionEav P p impl N k) := by
  refine ⟨fun (i : Fin 2) hi => ?_, hcost⟩
  show (if i = 0 then ID.Correct p impl else ID.Secure p impl ID.Attack.eavesdropping)
  split_ifs with h0
  · exact correct_of_lawsC hv hl
  · have hd : DLHash.dlPremise P k ∈ (submissionEav P p impl N k).deps i := by
      simp [submissionEav, h0]
    have hk : DLog.dl.HardAt P k := hi _ hd
    exact eav_secureL hv hcq hqt hl hred hsim hk lamD hlamD hpar hpar' hqt'

end SchnorrID
end Foundations
