import Definitions.Def_Foundations_Impl_GGM_RedKits

/-!
# The GGM reduction (Theorem 4.10): a fixed encoding of the simulated challenger's states

`Def_Foundations_Impl_GGM_RedKits` builds the reduction from a `RedKit`, whose encoding of the
states `RSt` is left to the kit. This file fixes one encoding, so that the two parts of a kit can be
built independently:

* `encRSt st = ⟨1^ω, 1^i, r, 1^cap, ⟨⟨u₁, [b₁], v₁⟩, …⟩⟩` (`encodeTuple`; numbers in unary, the
  table as a tuple of triples `(node, isSeed, word)`);
* `length_encRSt_le`: on the reachable states `Good p ℓ t₁ N`, `|encRSt st| ≤ encBound N`, linear in
  `N`;
* `HandlerSpec p ℓ t₁ c d`: for every `g` computing `f`, a handler routine realizing `hO` on
  `encRSt` within `q₀ N + q₁ |q|` steps, `q₀ N ≤ c (cost g · (N + 1))^d`, `q₁ ≤ c`,
  `linDescFactor (H N) ≤ c (cost g · (N + 1))^d` (one routine per capacity `N`);
* `PreSpec p t₁ c d`: preparation machines `Pre t₂` with the law of `RedKit.pre_run` on `encRSt`
  and `cost (Pre t₂) ≤ c · (2^{t₂})^d`;
* `redKit_of_specs`: the two specifications give the polynomial kits of `RedKit` (the hypothesis of
  `GGM.reduction_of_kits`).

The two specifications are the theorem nodes `Foundations.GGM.handler_exists` and
`Foundations.GGM.pre_exists`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Foundations.GGM

open SigabaNeo SigabaNeo.Inline Cslib

/-! ### The encoding -/

/-- The encoding of a table entry: `⟨u, [isSeed], word⟩`. -/
def encE (e : List Bool × (Bool × List Bool)) : List Bool := encodeTuple [e.1, [e.2.1], e.2.2]

/-- **The encoding of the states.** -/
def encRSt (st : RSt) : List Bool :=
  encodeTuple [List.replicate st.w true, List.replicate st.i true, st.r,
    List.replicate st.cap true, encodeTuple (st.T.map encE)]

theorem length_encodeTuple' (xs : List (List Bool)) :
    (encodeTuple xs).length = (xs.map fun x => 2 * x.length + 1).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Tape.Prog.encodeTuple_cons, List.length_append, Tape.Prog.length_frame, ih]
    simp

/-- The bound on the encoded entries. -/
def entBound (p : PRG.Params) (ell : ℕ) : ℕ := 2 * ell + 4 * p.seedLen + 6

/-- The bound on the encoded states with the capacity `N`. -/
def encBound (p : PRG.Params) (ell t1 N : ℕ) : ℕ :=
  2 * 2 ^ t1 + 4 * N + 4 * p.seedLen + 2 * (N * (2 * entBound p ell + 1)) + 6

theorem length_encE_le (p : PRG.Params) (ell : ℕ) (e : List Bool × (Bool × List Bool))
    (h1 : e.1.length ≤ ell) (h2 : e.2.2.length ≤ p.seedLen + p.seedLen) :
    (encE e).length ≤ entBound p ell := by
  unfold encE entBound
  rw [length_encodeTuple']
  simp
  omega

theorem length_tableEnc_le (B : ℕ) : ∀ T : VTable, (∀ e ∈ T, (encE e).length ≤ B) →
    (encodeTuple (T.map encE)).length ≤ T.length * (2 * B + 1)
  | [], _ => by simp [encodeTuple]
  | e :: T, h => by
    simp only [List.map_cons, Tape.Prog.encodeTuple_cons, List.length_append,
      Tape.Prog.length_frame, List.length_cons]
    have h1 := h e (List.mem_cons_self ..)
    have h2 := length_tableEnc_le B T fun e' he' => h e' (List.mem_cons_of_mem _ he')
    have e : (T.length + 1) * (2 * B + 1) = T.length * (2 * B + 1) + (2 * B + 1) := by ring
    omega

/-- **The encoded reachable states are bounded**, linearly in the capacity. -/
theorem length_encRSt_le (p : PRG.Params) (ell t1 N : ℕ) (st : RSt) (hs : Good p ell t1 N st) :
    (encRSt st).length ≤ encBound p ell t1 N := by
  obtain ⟨hw, hi, hr, hc, hT, he⟩ := hs
  have hE : ∀ e ∈ st.T, (encE e).length ≤ entBound p ell := by
    intro e hm
    obtain ⟨h1, h2⟩ := he e hm
    refine length_encE_le p ell e (h1.trans_le (lev_le ell st)) ?_
    rw [h2]; split_ifs <;> omega
  have hTl := length_tableEnc_le (entBound p ell) st.T hE
  have hTl' : st.T.length * (2 * entBound p ell + 1) ≤ N * (2 * entBound p ell + 1) :=
    Nat.mul_le_mul_right _ hT
  unfold encRSt encBound
  rw [length_encodeTuple']
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_replicate, hr,
    hc]
  omega

/-! ### The two specifications -/

/-- **The handler specification** (on the encoding `encRSt`). -/
def HandlerSpec (p : PRG.Params) (ell t1 c d : ℕ) : Prop :=
  ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
    (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
    ∃ (m : ℕ → ℕ) (H : (N : ℕ) → Fin 1 → Routine (m N + 3)) (q₀ : ℕ → ℕ) (q₁ : ℕ),
      (∀ N o q st, Good p ell t1 N st →
        (H N o).RunsIn (q₀ N + q₁ * q.length) (layout q [] (encRSt st))
          ((hO p.seedLen f ell (o, q) st).map (fun x => layout q x.1 (encRSt x.2)))) ∧
      (∀ N, q₀ N ≤ c * (PRG.cost g * (N + 1)) ^ d) ∧ q₁ ≤ c ∧
      ∀ N, linDescFactor (H N) ≤ c * (PRG.cost g * (N + 1)) ^ d

/-- **The preparation specification** (on the encoding `encRSt`). -/
def PreSpec (p : PRG.Params) (t1 c d : ℕ) : Prop :=
  ∃ Pre : ℕ → Machine,
    (∀ t2 r, r.length = p.outLen →
      (Pre t2).run (PRG.challengeWord p r) =
        (NumberKit.expSampler (2 ^ t1) t1).bind fun ω =>
          (NumberKit.expSampler (2 ^ t2) t2).bind fun i =>
            PMF.pure (encRSt (init ω i r (2 ^ t2)))) ∧
    ∀ t2, (Pre t2).cost ≤ c * (2 ^ t2) ^ d

theorem pow_mono_exp {x a b : ℕ} (hx : 1 ≤ x) (hab : a ≤ b) : x ^ a ≤ x ^ b :=
  Nat.pow_le_pow_right hx hab

/-- **The two specifications give polynomial kits.** -/
theorem redKit_of_specs (p : PRG.Params) (ell t1 : ℕ) {c₁ d₁ c₂ d₂ : ℕ}
    (hH : HandlerSpec p ell t1 c₁ d₁) (hP : PreSpec p t1 c₂ d₂) :
    ∃ c d : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∃ K : RedKit p ell t1 f, PolyKit p ell t1 f c d g K := by
  obtain ⟨Pre, hlaw, hcost⟩ := hP
  set cE := 2 * 2 ^ t1 + 4 + 4 * p.seedLen + 2 * (2 * entBound p ell + 1) + 6 with hcE
  refine ⟨c₁ + c₂ + cE, d₁ + d₂ + 1, fun g f hf hfl => ?_⟩
  obtain ⟨m, H, q₀, q₁, hruns, hq0, hq1, hlin⟩ := hH g f hf hfl
  let K : RedKit p ell t1 f :=
    { m := m
      H := H
      enc := encRSt
      q₀ := q₀
      q₁ := q₁
      E := encBound p ell t1
      runs := hruns
      encLen := fun N st hs => length_encRSt_le p ell t1 N st hs
      Pre := Pre
      pre_run := hlaw }
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro N
    set γ := PRG.cost g
    have hγ : 1 ≤ γ := one_le_prgCost g
    set Y := γ * (N + 1)
    have hY : N + 1 ≤ Y := Nat.le_mul_of_pos_left _ hγ
    have hY1 : 1 ≤ Y := by omega
    have h1 : q₀ N ≤ c₁ * Y ^ (d₁ + d₂ + 1) :=
      (hq0 N).trans (Nat.mul_le_mul_left _ (pow_mono_exp hY1 (by omega)))
    have h2 : encBound p ell t1 N ≤ cE * Y ^ (d₁ + d₂ + 1) := by
      have hYp : Y ≤ Y ^ (d₁ + d₂ + 1) := by
        calc Y = Y ^ 1 := (pow_one _).symm
          _ ≤ _ := pow_mono_exp hY1 (by omega)
      calc encBound p ell t1 N ≤ cE * (N + 1) := by
            unfold encBound
            set B' := 2 * entBound p ell + 1
            have h1 : (4 + 2 * B') * N ≤ cE * N := Nat.mul_le_mul_right _ (by omega)
            have h2 : cE * (N + 1) = cE * N + cE := by ring
            have h3 : 4 * N + 2 * (N * B') = (4 + 2 * B') * N := by ring
            omega
        _ ≤ cE * Y ^ (d₁ + d₂ + 1) := Nat.mul_le_mul_left _ (hY.trans hYp)
    calc q₀ N + encBound p ell t1 N ≤ c₁ * Y ^ (d₁ + d₂ + 1) + cE * Y ^ (d₁ + d₂ + 1) :=
          Nat.add_le_add h1 h2
      _ = (c₁ + cE) * Y ^ (d₁ + d₂ + 1) := by ring
      _ ≤ (c₁ + c₂ + cE) * Y ^ (d₁ + d₂ + 1) := Nat.mul_le_mul_right _ (by omega)
  · show q₁ ≤ c₁ + c₂ + cE; omega
  · intro N
    have hγ : 1 ≤ PRG.cost g := one_le_prgCost g
    have hY1 : 1 ≤ PRG.cost g * (N + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc linDescFactor (H N) ≤ c₁ * (PRG.cost g * (N + 1)) ^ d₁ := hlin N
      _ ≤ c₁ * (PRG.cost g * (N + 1)) ^ (d₁ + d₂ + 1) :=
          Nat.mul_le_mul_left _ (pow_mono_exp hY1 (by omega))
      _ ≤ (c₁ + c₂ + cE) * (PRG.cost g * (N + 1)) ^ (d₁ + d₂ + 1) :=
          Nat.mul_le_mul_right _ (by omega)
  · intro t2
    show (Pre t2).cost ≤ (c₁ + c₂ + cE) * (2 ^ t2) ^ (d₁ + d₂ + 1)
    have h2 : 1 ≤ 2 ^ t2 := Nat.one_le_two_pow
    calc (Pre t2).cost ≤ c₂ * (2 ^ t2) ^ d₂ := hcost t2
      _ ≤ c₂ * (2 ^ t2) ^ (d₁ + d₂ + 1) := Nat.mul_le_mul_left _ (pow_mono_exp h2 (by omega))
      _ ≤ (c₁ + c₂ + cE) * (2 ^ t2) ^ (d₁ + d₂ + 1) := Nat.mul_le_mul_right _ (by omega)

end Foundations.GGM
