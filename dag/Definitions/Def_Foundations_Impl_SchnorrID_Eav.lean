import Definitions.Def_Foundations_Impl_SchnorrID_Direct
import Definitions.Def_Foundations_Impl_SchnorrID_Hybrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds

/-!
# Schnorr's identification protocol is secure against eavesdropping (Theorems 19.3–19.5)

Boneh–Shoup (v0.6), Theorem 19.3 (p. 761: direct security and HVZK give eavesdropping security,
`ID2adv[A] = ID1adv[B]` where `B` runs `A` and answers its transcript requests with `Sim(vk)`),
Theorem 19.4 (Schnorr's protocol is HVZK: `α_z ←R Z_q`, `c ←R C`, `u_t ← g^{α_z}/u^c`) and
Theorem 19.5.

**Statistical HVZK.** With exponents from `t` fair coins (`expSampler q t`), the simulated
transcript `simTr` (`c ←R {0,1}^ℓ`, `α_z ← expSampler q t`, `u_t = g^{α_z}/u^c`) is not equal in
law to an honest one (`Schnorr.not_specialHVZK_of_laws`), but each expectation of a `[0, 1]`-valued
function moves by at most `q / 2^t` (`honest_close`: the honest `(u_t, α_z)` is the simulated one
at the coins shifted by `α c mod q`). Over the at most `time A` transcript requests of a run
(`Turing.MultiTapePTM.query_bounds_runOracle`), the hybrid argument (`Split.exp_le_hybrid`) gives
`Pr[A wins against real transcripts] ≤ Pr[A wins against simulated ones] + time A · q / 2^t`
(`winE_le`); the book's equality becomes this statistical bound.

**The wrapper.** `SimWrapper P p ℓ t impl K e`: every eavesdropper `A : Machine 4` has a direct
impersonator `B : Machine 3` with `cost B ≤ K · cost A · (w + ℓ + t + 1)^e` that wins, on every
`vk = g^α`, at least as often as `A` against the challenger answering transcripts with `simTr`
(`osim`). It is the machine part of Theorem 19.3 (the "elementary wrapper" `B` that runs `Sim`),
the theorem node `Foundations.SchnorrID.sim_wrapper` (open).

**Result** (`eav_secure`): with `RewindReduction` (`K, e`), `SimWrapper` (`K', e'`) and DL with
`k` bits, the protocol is secure against eavesdropping with `λ` bits when, for some `λ_d`,
`2λ_d + 3 ≤ ℓ`, `2^{2λ_d+3} K (w + ℓ + 1)^e ≤ 2^k` (direct security with `λ_d` bits),
`2^{λ+1} K' (w + ℓ + t + 1)^{e'} ≤ 2^{λ_d}` and `q · 2^{λ+1} ≤ 2^t`.
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo DLog NumberKit Schnorr Cslib
open scoped ENNReal

/-- The queries of an eavesdropper: channel `0` transcript, `1` begin impersonation, `2` verifier
open, `3` verifier finish. -/
abbrev Q4 := Fin 4 × List Bool

/-- The eavesdropping challenger seen by a `Machine 4` (channels `0, 3, 4, 5`). -/
noncomputable def oeav (p : ID.Params) (impl : Impl ID.sig) (vk sk : List Bool) :
    Q4 → StateT ID.GameState PMF (List Bool) := fun q =>
  ID.oracle p impl ID.Attack.eavesdropping vk sk (ID.Attack.eavesdropping.channels.get q.1, q.2)

/-- The simulated transcript for `u = g^α` (Theorem 19.4): `c ←R {0,1}^ℓ`,
`α_z ← expSampler q t`, `u_t = g^{α_z} / u^c`, output `(u_t, c, α_z)`. -/
noncomputable def simTr (P : ZpParams) (ℓ t α : ℕ) : PMF (List Bool) :=
  (uniformWord ℓ).bind fun c => (expSampler P.q t).map fun a =>
    encodeTuple [grp P (simT P (Schnorr.gen P ^ α).val (cval c) a), c, sc P a]

/-- The challenger answering transcript requests with `simTr` (the rest as `oeav`). -/
noncomputable def osim (P : ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig) (α : ℕ) :
    Q4 → StateT ID.GameState PMF (List Bool) := fun q s =>
  if q.1 = 0 then
    (if s.impersonating then PMF.pure ([], s) else (simTr P ℓ t α).map fun w => (w, s))
  else oeav p impl (vkOf P α) (sc P α) q s

/-- The program of an eavesdropper on the parameters and `vk`. -/
noncomputable def progOf4 (p : ID.Params) (A : Machine 4) (vk : List Bool) :
    Split.Prog Q4 (List Bool) (List Bool) :=
  A.machine.runOracle A.time (encodeTuple [ID.paramsWord p, vk])

/-- **The machine part of Theorem 19.3**: a direct impersonator `B` running `A` with simulated
transcripts. -/
def SimWrapper (P : ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig) (K e : ℕ) : Prop :=
  ∀ A : Machine 4, ∃ B : Machine 3, B.cost ≤ K * A.cost * (P.width + ℓ + t + 1) ^ e ∧
    ∀ α, α < P.q →
      (ProbOracleComp.runWith (osim P p ℓ t impl α) (progOf4 p A (vkOf P α)) {}).toOuterMeasure
        {x | x.2.won = true} ≤ winAt P p impl B α

variable {P : ZpParams} {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}

/-! ### Honest transcripts are close to simulated ones -/

/-- The law of an honest transcript word. -/
theorem honest_transcript (hv : P.Valid) (hl : Laws P p ℓ t impl) {α : ℕ} (hα : α < P.q) :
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

theorem tsum_bind_comm {β γ δ : Type} (μ : PMF β) (ν : PMF γ) (g : β → γ → δ)
    (f : δ → ℝ≥0∞) :
    ∑' x, (μ.bind fun b => ν.map fun c => g b c) x * f x =
      ∑' x, (ν.bind fun c => μ.map fun b => g b c) x * f x := by
  rw [tsum_bind_mul, tsum_bind_mul]
  simp only [tsum_map_mul]
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun c => tsum_congr fun b => by ring

/-- **Statistical HVZK for transcripts**: every expectation of a `[0, 1]`-valued function of the
honest transcript is at most that of the simulated one plus `q / 2^t`. -/
theorem honest_close (hv : P.Valid) (hl : Laws P p ℓ t impl) {α : ℕ} (hα : α < P.q)
    (f : List Bool → ℝ≥0∞) (hf : ∀ x, f x ≤ 1) :
    ∑' x, ((ID.honestRun p impl (vkOf P α) (sc P α)).map
        (fun r => encodeTuple [r.1.1, r.1.2.1, r.1.2.2])) x * f x ≤
      ∑' x, simTr P ℓ t α x * f x + (P.q : ℝ≥0∞) / 2 ^ t := by
  have := fact_p hv
  have hq := hv.2.1.pos
  rw [honest_transcript hv hl hα, tsum_bind_comm, simTr, tsum_bind_mul, tsum_bind_mul,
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

/-- The cost of a query for the hybrid: `1` for a transcript request. -/
def trCost (q : Q4) : ℕ := if q.1 = 0 then 1 else 0

theorem toOM_eq_tsum {β : Type} (μ : PMF β) (S : Set β) :
    μ.toOuterMeasure S = ∑' x, μ x * S.indicator 1 x := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ S <;> simp [hx]

/-- **Real transcripts versus simulated ones**: the winning probability moves by at most
`time A · q / 2^t`. -/
theorem winE_le (hv : P.Valid) (hl : Laws P p ℓ t impl) (A : Machine 4) {α : ℕ} (hα : α < P.q) :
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
        have h := honest_close hv hl hα (fun x => f (x, s)) (fun x => hf _)
        rw [tsum_map_mul] at h
        exact h
      · simp
    · rw [show osim P p ℓ t impl α (i, w) s = oeav p impl (vkOf P α) (sc P α) (i, w) s from
        if_neg h0]
      exact le_self_add

/-! ### Eavesdropping security -/

/-- **Theorems 19.3–19.5 with the machine parts as hypotheses**: security against eavesdropping
with `λ` bits. -/
theorem eav_secure (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hqt : P.q ≤ 2 ^ t)
    (hl : Laws P p ℓ t impl) {K e K' e' k : ℕ} (hred : RewindReduction P p ℓ impl K e)
    (hsim : SimWrapper P p ℓ t impl K' e') (hk : DLog.dl.HardAt P k) (lamD : ℕ)
    (hlamD : 2 * lamD + 3 ≤ ℓ) (hpar : 2 ^ (2 * lamD + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k)
    (hpar' : 2 ^ (p.secBits + 1) * K' * (P.width + ℓ + t + 1) ^ e' ≤ 2 ^ lamD)
    (hqt' : P.q * 2 ^ (p.secBits + 1) ≤ 2 ^ t) :
    ID.Secure p impl ID.Attack.eavesdropping := by
  intro A
  have hq : 1 ≤ P.q := hv.2.1.one_lt.le
  obtain ⟨B, hBc, hB⟩ := hsim A
  have hdir := winBits_of_reduction hv hcq hqt hl hred hk lamD hlamD hpar B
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
      exact (winE_le hv hl A hαq).trans (by gcongr; exact hB α hαq)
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

/-- A submission for `IDEavesdrop p` over the DL registry. -/
noncomputable def submissionEav (P : ZpParams) (p : ID.Params) (impl : Impl ID.sig) (N k : ℕ) :
    Submission (IDEavesdrop p) DLHash.dlRegistry where
  impl := impl
  deps := fun i : Fin 2 => if i = 0 then [] else [DLHash.dlPremise P k]
  N := N

/-- **`Spec` of `IDEavesdrop p`** from the laws and the two machine parts. -/
theorem spec_eav_of_laws (P : ZpParams) (p : ID.Params) (ℓ t : ℕ) (impl : Impl ID.sig)
    (N k K e K' e' lamD : ℕ) (hv : P.Valid) (hcq : 2 ^ ℓ ≤ P.q) (hqt : P.q ≤ 2 ^ t)
    (hl : Laws P p ℓ t impl) (hred : RewindReduction P p ℓ impl K e)
    (hsim : SimWrapper P p ℓ t impl K' e') (hlamD : 2 * lamD + 3 ≤ ℓ)
    (hpar : 2 ^ (2 * lamD + 3) * K * (P.width + ℓ + 1) ^ e ≤ 2 ^ k)
    (hpar' : 2 ^ (p.secBits + 1) * K' * (P.width + ℓ + t + 1) ^ e' ≤ 2 ^ lamD)
    (hqt' : P.q * 2 ^ (p.secBits + 1) ≤ 2 ^ t) (hcost : ID.cost impl ≤ N) :
    Spec (IDEavesdrop p) DLHash.dlRegistry (submissionEav P p impl N k) := by
  refine ⟨fun (i : Fin 2) hi => ?_, hcost⟩
  show (if i = 0 then ID.Correct p impl else ID.Secure p impl ID.Attack.eavesdropping)
  split_ifs with h0
  · exact correct_of_laws hv hl
  · have hd : DLHash.dlPremise P k ∈ (submissionEav P p impl N k).deps i := by
      simp [submissionEav, h0]
    have hk : DLog.dl.HardAt P k := hi _ hd
    exact eav_secure hv hcq hqt hl hred hsim hk lamD hlamD hpar hpar' hqt'

end SchnorrID
end Foundations
