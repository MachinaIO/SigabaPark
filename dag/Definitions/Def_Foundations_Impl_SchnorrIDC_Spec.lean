import Definitions.Def_Foundations_Impl_SchnorrIDC
import Definitions.Def_Foundations_Impl_SchnorrID_Eav

/-!
# Schnorr's identification protocol under `LawsC`: direct and eavesdropping security

Boneh–Shoup (v0.6), Theorems 19.1 (p. 757) and 19.3–19.5 (pp. 760–762), with the satisfiable
laws `LawsC` (`Def_Foundations_Impl_SchnorrIDC`). The derivations are those of
`Def_Foundations_Impl_SchnorrID_Direct` and `_Eav` (which assume the unsatisfiable `Laws`), with
the forked experiment `forkOutC`:

* `RewindReductionC P p ℓ impl K e`: every impersonator `A : Machine 3` has a DL attacker `B` with
  `cost B ≤ K · cost A · (w + ℓ + 1)^e` whose output law dominates `forkOutC` (open machine node
  `Foundations.SchnorrID.rewind_machineC`);
* `winBits_of_reductionC`, `secure_of_reductionC`, `spec_of_lawsC` (direct attacks: the
  conditions `q ≤ 2^t`, `2λ + 3 ≤ ℓ`, `2^{2λ+3} K (w + ℓ + 1)^e ≤ 2^k`);
* `honest_transcriptC`, `honest_closeC`, `winE_leC`, `eav_secureC`, `spec_eav_of_lawsC`
  (eavesdropping: with the unchanged `SimWrapper` machine part).
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo DLog NumberKit Schnorr Cslib
open scoped ENNReal


/-- **The machine part of the proof of Theorem 19.1**: every impersonator `A` has a DL attacker
`B` of cost at most `K · cost A · (w + ℓ + 1)^e` whose output law dominates, on every word, that
of the forked experiment on the instance `g^α` (for every `α ∈ Z_q`). -/
def RewindReductionC (P : ZpParams) (p : ID.Params) (ℓ : ℕ) (impl : Impl ID.sig) (K e : ℕ) :
    Prop :=
  ∀ A : Machine 3, ∃ B : Machine, B.cost ≤ K * A.cost * (P.width + ℓ + 1) ^ e ∧
    ∀ α, α < P.q → ∀ w, forkOutC P p ℓ impl A α (some w) ≤ B.run (P.elt α) w

variable {P : ZpParams} {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}

/-- **Theorem 19.1 (with the machine part as a hypothesis)**, with `λ` bits for any `λ`. -/
theorem winBits_of_reductionC (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hqt : P.q ≤ 2 ^ t)
    (hl : LawsC P p ℓ t impl) {K e k : ℕ} (hred : RewindReductionC P p ℓ impl K e)
    (hk : DLog.dl.HardAt P k) (lam : ℕ) (hlam : 2 * lam + 3 ≤ ℓ)
    (hpar : 2 ^ (2 * lam + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k) (A : Machine 3) :
    WinBits lam A.cost (prob (ID.exp p impl ID.Attack.direct A) fun r => r.2.won = true) := by
  obtain ⟨B, hBc, hB⟩ := hred A
  have hq : 1 ≤ P.q := hv.2.1.one_lt.le
  set eU := ∑' α, uniformZ P.q α * winAt P p impl A α with heU
  set fU := ∑' α, uniformZ P.q α * forkOutC P p ℓ impl A α (some (sc P α)) with hfU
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
  have hrew := rewinding_boundC hv hcq hl A
  have hexp := prob_exp_leC hv hl A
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
theorem secure_of_reductionC (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hqt : P.q ≤ 2 ^ t)
    (hl : LawsC P p ℓ t impl) {K e k : ℕ} (hred : RewindReductionC P p ℓ impl K e)
    (hk : DLog.dl.HardAt P k) (hlam : 2 * p.secBits + 3 ≤ ℓ)
    (hpar : 2 ^ (2 * p.secBits + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k) :
    ID.Secure p impl ID.Attack.direct := fun A =>
  winBits_of_reductionC hv hcq hqt hl hred hk p.secBits hlam hpar A

/-! ### Submissions -/

/-- **`Spec` for every implementation with Schnorr's laws, given the rewinding reduction**:
correct, and secure against direct attacks with `λ` bits when DL has `k` bits at `P`. -/
theorem spec_of_lawsC (P : ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig) (N k K e : ℕ)
    (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hqt : P.q ≤ 2 ^ t) (hl : LawsC P p ℓ t impl)
    (hred : RewindReductionC P p ℓ impl K e) (hlam : 2 * p.secBits + 3 ≤ ℓ)
    (hpar : 2 ^ (2 * p.secBits + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k)
    (hcost : ID.cost impl ≤ N) :
    Spec (IDDirect p) DLHash.dlRegistry (submission P p impl N k) := by
  refine ⟨fun (i : Fin 2) hi => ?_, hcost⟩
  show (if i = 0 then ID.Correct p impl else ID.Secure p impl ID.Attack.direct)
  split_ifs with h0
  · exact correct_of_lawsC hv hl
  · have hd : DLHash.dlPremise P k ∈ (submission P p impl N k).deps i := by
      simp [submission, h0]
    have hk : DLog.dl.HardAt P k := hi _ hd
    exact secure_of_reductionC hv hcq hqt hl hred hk hlam hpar




/-! ### Honest transcripts are close to simulated ones -/

/-- The law of an honest transcript word. -/
theorem honest_transcriptC (hv : P.Valid) (hl : LawsC P p ℓ t impl) {α : ℕ} (hα : α < P.q) :
    (ID.honestRun p impl (vkOf P α) (sc P α)).map (fun r => encodeTuple [r.1.1, r.1.2.1, r.1.2.2]) =
      (expSampler P.q t).bind fun b => (uniformWord ℓ).map fun c =>
        encodeTuple [grp P (Schnorr.gen P ^ b).val, c, sc P ((b + α * cval c) % P.q)] := by
  have hq := hv.2.1.pos
  rw [ID.honestRun, hl.prove1 α hα, PMF.bind_map, PMF.map_bind]
  refine bind_congr_on_support _ fun b hb => ?_
  have hbq := lt_of_mem_support_expSampler hq hb
  simp only [Function.comp_apply]
  rw [hl.verify1, PMF.bind_map, PMF.map_bind, ← PMF.bind_pure_comp]
  refine bind_congr_on_support _ fun c hc => ?_
  have hcl := mem_support_uniformWord hc
  simp only [Function.comp_apply]
  rw [hl.prove2 α b hα hbq c hcl, PMF.pure_bind, PMF.map_comp]
  convert PMF.map_const _ (encodeTuple [grp P (Schnorr.gen P ^ b).val, c,
    sc P ((b + α * cval c) % P.q)]) using 2
  rfl

/-- **Statistical HVZK for transcripts**: every expectation of a `[0, 1]`-valued function of the
honest transcript is at most that of the simulated one plus `q / 2^t`. -/
theorem honest_closeC (hv : P.Valid) (hl : LawsC P p ℓ t impl) {α : ℕ} (hα : α < P.q)
    (f : List Bool → ℝ≥0∞) (hf : ∀ x, f x ≤ 1) :
    ∑' x, ((ID.honestRun p impl (vkOf P α) (sc P α)).map
        (fun r => encodeTuple [r.1.1, r.1.2.1, r.1.2.2])) x * f x ≤
      ∑' x, simTr P ℓ t α x * f x + (P.q : ℝ≥0∞) / 2 ^ t := by
  have := fact_p hv
  have hq := hv.2.1.pos
  rw [honest_transcriptC hv hl hα, tsum_bind_comm, simTr, tsum_bind_mul, tsum_bind_mul,
    ← tsum_mul_add_const']
  refine ENNReal.tsum_le_tsum fun c => ?_
  gcongr
  set F : ℕ → List Bool := fun a => encodeTuple [grp P (simT P (Schnorr.gen P ^ α).val (cval c) a),
    c, sc P a] with hF
  set s := (α * cval c) % P.q with hs
  rw [tsum_map_mul, tsum_map_mul, expSampler, tsum_map_mul, tsum_map_mul]
  have key : ∀ r : ℕ, encodeTuple [grp P (Schnorr.gen P ^ (r % P.q)).val, c,
      sc P ((r % P.q + α * cval c) % P.q)] = F ((r + s) % P.q) := by
    intro r
    have e : (r % P.q + α * cval c) % P.q = (r + s) % P.q := by
      rw [hs, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hF, e]
    congr 3
    rw [simT, ZMod.natCast_zmod_val, gen_pow_mod hv, gen_pow_mod hv, pow_add, hs, gen_pow_mod hv,
      ← pow_mul, mul_inv_cancel_right₀ (pow_ne_zero _ (gen_ne_zero hv))]
  simp only [key]
  have h := Split.exp_shift_le t s (fun m => f (F (m % P.q))) (fun m => hf _)
  refine h.trans ?_
  gcongr
  exact_mod_cast (Nat.mod_lt _ hq).le
where
  tsum_mul_add_const' {β : Type} (μ : PMF β) (g : β → ℝ≥0∞) (k : ℝ≥0∞) :
      ∑' x, μ x * (g x + k) = ∑' x, μ x * g x + k := Split.tsum_mul_add_const μ g k

/-! ### The hybrid over the transcript requests -/

/-- **Real transcripts versus simulated ones**: the winning probability moves by at most
`time A · q / 2^t`. -/
theorem winE_leC (hv : P.Valid) (hl : LawsC P p ℓ t impl) (A : Machine 4) {α : ℕ} (hα : α < P.q) :
    (ProbOracleComp.runWith (oeav p impl (vkOf P α) (sc P α)) (progOf4 p A (vkOf P α)) {}).toOuterMeasure
        {x | x.2.won = true} ≤
      (ProbOracleComp.runWith (osim P p ℓ t impl α) (progOf4 p A (vkOf P α)) {}).toOuterMeasure
        {x | x.2.won = true} + A.time * ((P.q : ℝ≥0∞) / 2 ^ t) := by
  rw [toOM_eq_tsum, toOM_eq_tsum]
  have hb := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time
    (encodeTuple [ID.paramsWord p, vkOf P α])).1
  have hb' : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) trCost) (progOf4 p A (vkOf P α))
      A.time := hb.of_le fun q => by
    rcases q with m | q
    · simp
    · simp only [Sum.elim_inr, trCost]; split_ifs <;> simp
  refine Split.exp_le_hybrid _ _ trCost _ (fun q s hc => ?_) (fun q s f hf => ?_) _
    (fun x => by unfold Set.indicator; split_ifs <;> simp)
    hb' ({} : ID.GameState)
  · have h0 : q.1 ≠ 0 := by intro h; simp [trCost, h] at hc
    simp [osim, h0]
  · obtain ⟨i, w⟩ := q
    by_cases h0 : i = 0
    · subst h0
      have e : oeav p impl (vkOf P α) (sc P α) (0, w) s =
          if s.impersonating then PMF.pure ([], s) else
            ((ID.honestRun p impl (vkOf P α) (sc P α)).map
              (fun r => encodeTuple [r.1.1, r.1.2.1, r.1.2.2])).map fun x => (x, s) := by
        rw [oeav]
        cases hs : s.impersonating
        · simp only [ID.oracle, PMF.map_comp]
          simp [ID.Attack.eavesdropping, ID.Attack.channels, hs]
          rfl
        · simp [ID.oracle, ID.Attack.eavesdropping, ID.Attack.channels, hs]
      rw [e]
      simp only [osim, if_true]
      cases hs : s.impersonating
      · simp only [Bool.false_eq_true, if_false]
        rw [tsum_map_mul, tsum_map_mul, tsum_map_mul]
        have h := honest_closeC hv hl hα (fun x => f (x, s)) (fun x => hf _)
        rw [tsum_map_mul] at h
        exact h
      · simp
    · rw [show osim P p ℓ t impl α (i, w) s = oeav p impl (vkOf P α) (sc P α) (i, w) s from
        if_neg h0]
      exact le_self_add

/-! ### Eavesdropping security -/

/-- **Theorems 19.3–19.5 with the machine parts as hypotheses**: security against eavesdropping
with `λ` bits. -/
theorem eav_secureC (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hqt : P.q ≤ 2 ^ t)
    (hl : LawsC P p ℓ t impl) {K e K' e' k : ℕ} (hred : RewindReductionC P p ℓ impl K e)
    (hsim : SimWrapper P p ℓ t impl K' e') (hk : DLog.dl.HardAt P k) (lamD : ℕ)
    (hlamD : 2 * lamD + 3 ≤ ℓ) (hpar : 2 ^ (2 * lamD + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k)
    (hpar' : 2 ^ (p.secBits + 1) * K' * (P.width + ℓ + t + 1) ^ e' ≤ 2 ^ lamD)
    (hqt' : P.q * 2 ^ (p.secBits + 1) ≤ 2 ^ t) :
    ID.Secure p impl ID.Attack.eavesdropping := by
  intro A
  have hq : 1 ≤ P.q := hv.2.1.one_lt.le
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
  -- arithmetic
  unfold WinBits at hdir ⊢
  have hC : (1 : ℝ) ≤ A.cost := by exact_mod_cast A.one_le_cost
  have htime : (A.time : ℝ) ≤ A.cost := by
    have : A.time ≤ A.cost := Nat.le_add_right _ _
    exact_mod_cast this
  have hBc' : (B.cost : ℝ) ≤ K' * A.cost * ((P.width + ℓ + t + 1) ^ e' : ℕ) := by
    exact_mod_cast hBc
  have hpar'' : (2 : ℝ) ^ (p.secBits + 1) * K' * ((P.width + ℓ + t + 1) ^ e' : ℕ) ≤ 2 ^ lamD := by
    exact_mod_cast hpar'
  have hqt'' : (P.q : ℝ) * 2 ^ (p.secBits + 1) ≤ 2 ^ t := by exact_mod_cast hqt'
  set L := (2 : ℝ) ^ p.secBits
  set ε := prob (ID.exp p impl ID.Attack.eavesdropping A) (fun r => r.2.won = true)
  set εB := prob (ID.exp p impl ID.Attack.direct B) (fun r => r.2.won = true)
  have hL : 0 < L := by positivity
  have h2d : (0 : ℝ) < 2 ^ lamD := by positivity
  have h2t : (0 : ℝ) < 2 ^ t := by positivity
  -- `2^λ εB ≤ cost A / 2`
  have h1 : L * εB ≤ A.cost / 2 := by
    have hdir' : (2 : ℝ) ^ lamD * εB ≤ B.cost := hdir
    have : (2 : ℝ) ^ lamD * (L * εB) ≤ 2 ^ lamD * (A.cost / 2) := by
      have e2 : (2 : ℝ) ^ (p.secBits + 1) = 2 * L := by rw [pow_succ]; ring
      rw [e2] at hpar''
      have hY : (0 : ℝ) ≤ ((P.width + ℓ + t + 1) ^ e' : ℕ) := by positivity
      have hK' : (0 : ℝ) ≤ K' := by positivity
      calc (2 : ℝ) ^ lamD * (L * εB) = L * (2 ^ lamD * εB) := by ring
        _ ≤ L * (K' * A.cost * ((P.width + ℓ + t + 1) ^ e' : ℕ)) := by
            exact mul_le_mul_of_nonneg_left (hdir'.trans hBc') hL.le
        _ = (2 * L * K' * ((P.width + ℓ + t + 1) ^ e' : ℕ)) * (A.cost / 2) := by ring
        _ ≤ 2 ^ lamD * (A.cost / 2) := by gcongr
    exact le_of_mul_le_mul_left this h2d
  -- `2^λ time q / 2^t ≤ cost A / 2`
  have h2 : L * (A.time * (P.q / 2 ^ t)) ≤ A.cost / 2 := by
    have e2 : (2 : ℝ) ^ (p.secBits + 1) = 2 * L := by rw [pow_succ]; ring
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

/-- **`Spec` of `IDEavesdrop p`** from the laws and the two machine parts. -/
theorem spec_eav_of_lawsC (P : ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig)
    (N k K e K' e' lamD : ℕ) (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hqt : P.q ≤ 2 ^ t)
    (hl : LawsC P p ℓ t impl) (hred : RewindReductionC P p ℓ impl K e)
    (hsim : SimWrapper P p ℓ t impl K' e') (hlamD : 2 * lamD + 3 ≤ ℓ)
    (hpar : 2 ^ (2 * lamD + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k)
    (hpar' : 2 ^ (p.secBits + 1) * K' * (P.width + ℓ + t + 1) ^ e' ≤ 2 ^ lamD)
    (hqt' : P.q * 2 ^ (p.secBits + 1) ≤ 2 ^ t) (hcost : ID.cost impl ≤ N) :
    Spec (IDEavesdrop p) DLHash.dlRegistry (submissionEav P p impl N k) := by
  refine ⟨fun (i : Fin 2) hi => ?_, hcost⟩
  show (if i = 0 then ID.Correct p impl else ID.Secure p impl ID.Attack.eavesdropping)
  split_ifs with h0
  · exact correct_of_lawsC hv hl
  · have hd : DLHash.dlPremise P k ∈ (submissionEav P p impl N k).deps i := by
      simp [submissionEav, h0]
    have hk : DLog.dl.HardAt P k := hi _ hd
    exact eav_secureC hv hcq hqt hl hred hsim hk lamD hlamD hpar hpar' hqt'



end SchnorrID
end Foundations
