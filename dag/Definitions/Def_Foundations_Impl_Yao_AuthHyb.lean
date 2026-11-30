import Definitions.Def_Foundations_Impl_Yao_AuthGames

/-!
# Yao's garbled circuits: the hybrids of the authenticity proof

The authenticity proof of the standard-model `Garble0` (`Def_Foundations_Impl_Yao`; Boneh–Shoup
Section 23.3.5, Attack Game 23.2) runs through the hybrids of the obliviousness proof
(`Def_Foundations_Impl_Yao_Hybrid`): in hybrid `i` the masks under the inactive keys of the wires
`w < i` are random functions and the rows using them carry no plaintext. The event tracked is
`ForgeE` (`Def_Foundations_Impl_Yao_AuthGames`): the adversary's output reveals, at some output
position `t`, the key of the inactive token of the output wire `o_t`.

* **Last hybrid** (`last_bound`): in hybrid `W` no inactive key is used at all
  (`hybView_last_indep`), so each position reveals one with probability `2^{-κ}`:
  `Pr[ForgeE] ≤ k · 2^{-κ}` (`k` the number of outputs).
* **The PRF adversary of step `j`.** The obstacle: when wire `j` is an output wire, the PRF
  adversary does not know the inactive key of wire `j` (it is the PRF key) and cannot check a
  forgery on it. It checks it with its oracle instead: a forged token `c :: k'` at a position with
  wire `j` passes if `F(k', z*) = h(z*)` at the point `z* = ⟨s⟩ ‖ 0 0 0` that the garbling never
  uses (`s < 2^ι`). Its event `BEv` is: a revealed inactive key at a position whose wire is not
  `j`, or a passed test at a position whose wire is `j`. `AuthReductionLaw` states its law.
  - Real side (`auth_real_side`): with `h = F(k, ·)` the PRF key is the inactive key of wire `j`
    of hybrid `j`, and a revealed key passes the test, so `Pr_{hyb j}[ForgeE] ≤ Pr[B → 1]`.
  - Ideal side (`auth_ideal_side`): with a random function `h`, the value `h(z*)` is independent
    of everything `A` sees, so a test passes with probability `2^{-(κ+1)}` per position, and the
    rest is hybrid `j + 1` (the shift of `Def_Foundations_Impl_Yao_Shift`, which leaves the keys
    unchanged): `Pr[B → 1] ≤ Pr_{hyb j+1}[ForgeE] + k · 2^{-(κ+1)}`.
-/

namespace Foundations.Yao

open SigabaNeo Garbling Cslib

/-- **Union bound** over `t < n`. -/
theorem toOuterMeasure_exists_lt_le {α : Type} (μ : PMF α) (n : ℕ) (E : ℕ → α → Prop)
    (ε : ENNReal) (h : ∀ t < n, μ.toOuterMeasure {a | E t a} ≤ ε) :
    μ.toOuterMeasure {a | ∃ t < n, E t a} ≤ n * ε := by
  have hs : {a | ∃ t < n, E t a} = ⋃ t ∈ Finset.range n, {a | E t a} := by
    ext a; simp
  rw [hs]
  calc μ.toOuterMeasure (⋃ t ∈ Finset.range n, {a | E t a})
      ≤ ∑ t ∈ Finset.range n, μ.toOuterMeasure {a | E t a} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _t ∈ Finset.range n, ε := Finset.sum_le_sum fun t ht => h t (Finset.mem_range.mp ht)
    _ = n * ε := by simp

/-! ### The last hybrid uses no inactive key -/

/-- **No inactive key is used in hybrid `W`**: changing the inactive key of a wire `i` changes
nothing. -/
theorem hybView_last_indep (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (hf : IsCircuit p f) (v : ℕ → Bool) (hv : Consistent p.inputs v 0 f.gates)
    (i : Fin (nW p)) (σ : HR p ι κ) (y : Fin κ → Bool) :
    hybView p ι κ F f v (nW p) (setKey i (!v i) σ y) = hybView p ι κ F f v (nW p) σ := by
  have hr : rOf (setKey i (!v i) σ y).1 = rOf σ.1 := rfl
  have hm : maskH F v (nW p) (setKey i (!v i) σ y) = maskH F v (nW p) σ := by
    funext w u z
    unfold maskH
    by_cases hwu : w = i.val ∧ u = !v i
    · obtain ⟨rfl, rfl⟩ := hwu
      have : idl v (nW p) i (!v i) = true := by simp [idl, i.isLt]
      rw [if_pos this, if_pos this]
      rfl
    · split_ifs
      · rfl
      · rw [kOf_setKey i _ σ y w u hwu]
  unfold hybView viewW
  rw [hr, hm]
  have htab : tables ι p.inputs (rOf σ.1) (maskH F v (nW p) σ)
      (tokOf (rOf σ.1) (kOf (setKey i (!v i) σ y).1)) (idl v (nW p)) 0 f.gates =
      tables ι p.inputs (rOf σ.1) (maskH F v (nW p) σ) (tokOf (rOf σ.1) (kOf σ.1))
        (idl v (nW p)) 0 f.gates := by
    apply tables_congr
    intro k hk a b
    apply row_congr_plain
    intro hd
    simp only [Nat.zero_add] at hd ⊢
    simp only [Bool.or_eq_false_iff] at hd
    unfold tokOf
    rw [kOf_setKey]
    rintro ⟨hC, hu⟩
    have hk' : k < p.gates := hf.1 ▸ hk
    have hA := rd_lt p.inputs k f.gates[k].1
    have hB := rd_lt p.inputs k f.gates[k].2
    have hcons := hv k hk
    simp only [Nat.zero_add] at hcons
    have hA' : xor a (rOf σ.1 (rd p.inputs k f.gates[k].1)) = v (rd p.inputs k f.gates[k].1) := by
      have := hd.1
      unfold idl at this
      simp only [decide_eq_false_iff_not, not_and, not_lt] at this
      by_contra hne
      have := this hne
      unfold nW at this
      omega
    have hB' : xor b (rOf σ.1 (rd p.inputs k f.gates[k].2)) = v (rd p.inputs k f.gates[k].2) := by
      have := hd.2
      unfold idl at this
      simp only [decide_eq_false_iff_not, not_and, not_lt] at this
      by_contra hne
      have := this hne
      unfold nW at this
      omega
    rw [hA', hB', ← hcons, hC] at hu
    cases hvi : v i.val <;> simp [hvi] at hu
  have hX : ((List.range (p.inputs + 1)).map fun w =>
      tokOf (rOf σ.1) (kOf (setKey i (!v i) σ y).1) w (v w)) =
      (List.range (p.inputs + 1)).map fun w => tokOf (rOf σ.1) (kOf σ.1) w (v w) := by
    apply List.map_congr_left
    intro w _
    unfold tokOf
    rw [kOf_setKey]
    rintro ⟨hw, hu⟩
    rw [hw] at hu
    cases hvi : v i.val <;> simp [hvi] at hu
  rw [htab, hX]

/-- The wire `w` as an element of `Fin W` (`0` beyond the wires). -/
def finW (p : Params) (w : ℕ) : Fin (nW p) :=
  if h : w < nW p then ⟨w, h⟩ else ⟨0, by unfold nW; omega⟩

theorem finW_val {p : Params} {w : ℕ} (h : w < nW p) : (finW p w).val = w := by
  simp [finW, h]

theorem kOf_eq_ofFn {p : Params} {κ : ℕ} (ρ : Rand p κ) {w : ℕ} (h : w < nW p) (u : Bool) :
    kOf ρ w u = List.ofFn (ρ.2 (finW p w) u) := by
  simp [kOf, finW, h]

theorem outW_lt {p : Params} {f : Circuit} (hf : IsCircuit p f) {t : ℕ} (ht : t < p.outputs) :
    outW f t < nW p := by
  have ht' : t < f.outs.length := by rw [hf.2.2.1]; exact ht
  have : outW f t = f.outs[t] := by simp [outW, List.getD_eq_getElem?_getD, ht']
  rw [this]
  exact hf.2.2.2 _ (List.getElem_mem ht')

/-- **The last hybrid**: an inactive output key is revealed with probability at most
`k · 2^{-κ}`. -/
theorem last_bound (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool) (A : Machine 1) :
    (runS p A (ansH p ι κ F (nW p))).toOuterMeasure {r | ForgeE p r} ≤
      p.outputs * ((2 : ENNReal) ^ κ)⁻¹ := by
  have hinv := runS_inv p A (ansH p ι κ F (nW p))
    (fun f x s => s.1 = f ∧ s.2.1 = x ∧ IsCircuit p f ∧ IsInput p x)
    (fun f x hf hx c hc => by
      unfold ansH at hc
      rw [PMF.support_map] at hc
      obtain ⟨σ, -, rfl⟩ := hc
      exact ⟨rfl, rfl, hf, hx⟩)
  have hsub : (runS p A (ansH p ι κ F (nW p))).toOuterMeasure {r | ForgeE p r} ≤
      (runS p A (ansH p ι κ F (nW p))).toOuterMeasure {r | ∃ t < p.outputs,
        ∃ f x σ, r.2 = some (f, x, σ) ∧ (tokAt p r.1 t).tail =
          List.ofFn (σ.1.2 (finW p (outW f t)) (!val f x (outW f t)))} := by
    apply PMF.toOuterMeasure_mono
    rintro ⟨Y, st⟩ ⟨⟨f, x, σ, hst, t, ht, hfa⟩, hr⟩
    obtain ⟨f', x', h1, h2, hf, -⟩ := hinv _ hr _ hst
    subst h1 h2
    refine ⟨t, ht, f, x, σ, hst, ?_⟩
    unfold ForgeAt at hfa
    rw [hfa, kOf_eq_ofFn σ.1 (outW_lt hf ht)]
  refine hsub.trans (toOuterMeasure_exists_lt_le _ _ _ _ fun t ht => ?_)
  refine runS_guess p A (fun f x σ => σ.1.2 (finW p (outW f t)) (!val f x (outW f t)))
    (fun f x σ y => setKey (finW p (outW f t)) (!val f x (outW f t)) σ y)
    (fun f x σ y => by simp [setKey]) (fun f x σ => by simp [setKey])
    (fun f x σ y y' => by simp [setKey])
    (fun f x σ => hybView p ι κ F f (val f x) (nW p) σ) (fun f x σ y hf hx => ?_)
    (fun f x Y y => (tokAt p Y t).tail = List.ofFn y) _ (fun f x Y => unif_ofFn_le κ _)
  have := hybView_last_indep p ι κ F f hf (val f x) (consistent_val' f hx) (finW p (outW f t)) σ y
  rwa [finW_val (outW_lt hf ht)] at this

/-! ### The PRF adversary of step `j` -/

/-- The PRF point `z* = ⟨s⟩ ‖ 0 0 0`, used by no gate (`s < 2^ι`). -/
def zStar (p : Params) (ι : ℕ) : List Bool := pt ι p.gates false false false

/-- The test of the token at position `t` against the oracle `h`: `k'` has `κ` bits and
`F(k', z*) = h(z*)`, for the token `c :: k'`. -/
def TestAt (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (h : List Bool → List Bool) (Y : List Bool) (t : ℕ) : Prop :=
  (tokAt p Y t).tail.length = κ ∧ F (tokAt p Y t).tail (zStar p ι) = h (zStar p ι)

/-- **The event of the PRF adversary of step `j`** with the oracle `h`: at some output position
`t`, the output reveals the inactive key of `o_t ≠ j`, or passes the test with `h` when
`o_t = j`. -/
def BEv (p : Params) {ι κ : ℕ} (F : List Bool → List Bool → List Bool) (j : ℕ)
    (h : List Bool → List Bool) (r : List Bool × Option (Circuit × List Bool × HR p ι κ)) : Prop :=
  ∃ f x σ, r.2 = some (f, x, σ) ∧ ∃ t < p.outputs,
    (outW f t ≠ j ∧ ForgeAt p f x σ.1 r.1 t) ∨ (outW f t = j ∧ TestAt p ι κ F h r.1 t)

/-- The answer of step `j` with the oracle function `h`, keeping the circuit, the input and the
randomness. -/
noncomputable def ansS (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool) (j : ℕ)
    (h : List Bool → List Bool) (f : Circuit) (x : List Bool) :
    PMF (List Bool × (Circuit × List Bool × HR p ι κ)) :=
  (unif (HR p ι κ)).map fun σ => (stepView p ι κ F f (val f x) j h σ, (f, x, σ))

open Classical in
/-- The output bit of an event, as a word. -/
noncomputable def bitW {α : Type} (E : α → Prop) (a : α) : List Bool := if E a then [true] else [false]

theorem bitW_congr {α β : Type} (E : α → Prop) (E' : β → Prop) (a : α) (b : β)
    (h : E a ↔ E' b) : bitW E a = bitW E' b := by
  unfold bitW
  by_cases ha : E a
  · rw [if_pos ha, if_pos (h.mp ha)]
  · rw [if_neg ha, if_neg (fun hb => ha (h.mpr hb))]

theorem bitW_eq_true {α : Type} (E : α → Prop) (a : α) : bitW E a = [true] ↔ E a := by
  unfold bitW
  split_ifs with h <;> simp [h]

/-- **The law of the PRF adversary `B` of step `j` against authenticity**: for every oracle
function `h`, `B` against the PRF challenger answering `h` runs `A` against the challenger
answering from step `j` with `h` (`ansS`) and outputs `1` iff the event `BEv … j h` holds. -/
def AuthReductionLaw (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool) (k : ℕ)
    (A B : Machine 1) (j : Fin (nW p)) : Prop :=
  ∀ h : List Bool → List Bool,
    (B.runWith (PRF.evalOracle (ι + 3) fun z => PMF.pure (h z))
        (PRF.paramsWord (prfParams k κ ι)) ()).map Prod.fst =
      (runS p A (ansS p ι κ F j h)).map (bitW (BEv p F j h))

/-- Step `i` with the PRF under the inactive key of wire `i` is hybrid `i`, pointwise. -/
theorem stepView_real_pt (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (v : ℕ → Bool) (i : Fin (nW p)) (σ : HR p ι κ) :
    stepView p ι κ F f v i (F (kOf σ.1 i (!v i))) σ = hybView p ι κ F f v i σ := by
  unfold stepView hybView
  congr 1
  funext w u z
  unfold maskS maskH
  by_cases hwu : w = i.val ∧ u = !v i
  · rw [if_pos hwu]
    have hid : idl v i w u = false := by simp [idl, hwu.1]
    rw [hid]
    obtain ⟨rfl, rfl⟩ := hwu
    rfl
  · rw [if_neg hwu]

/-- The run of `B` against the real PRF, as the average over the key. -/
theorem auth_real_law {p : Params} {ι κ k : ℕ} {F : List Bool → List Bool → List Bool}
    {A B : Machine 1} {j : Fin (nW p)} (g : Impl PRF.sig) (hc : PRFComputes (prfParams k κ ι) g F)
    (hB : AuthReductionLaw p ι κ F k A B j) :
    (PRF.prfExp (prfParams k κ ι) (PRF.realFun (prfParams k κ ι) g) B).map Prod.fst =
      (uniformWord κ).bind fun k' => (runS p A (ansS p ι κ F j (F k'))).map
        (bitW (BEv p F j (F k'))) := by
  unfold PRF.prfExp PRF.realFun
  rw [PMF.bind_map]
  show PMF.map Prod.fst ((uniformWord κ).bind ((fun g' => B.runWith (PRF.evalOracle (ι + 3) g')
      (PRF.paramsWord (prfParams k κ ι)) ()) ∘ fun k' => PRF.eval (prfParams k κ ι) g k')) = _
  have e1 : ((uniformWord κ).bind ((fun g' => B.runWith (PRF.evalOracle (ι + 3) g')
      (PRF.paramsWord (prfParams k κ ι)) ()) ∘ fun k' => PRF.eval (prfParams k κ ι) g k')) =
      (uniformWord κ).bind fun k' => B.runWith (PRF.evalOracle (ι + 3) fun z => PMF.pure (F k' z))
        (PRF.paramsWord (prfParams k κ ι)) () := by
    apply bind_congr_support
    intro k' hk'
    have hkl : k'.length = κ := BitString.length_of_mem_support_uniformList hk'
    simp only [Function.comp_apply]
    congr 1
    funext q s
    unfold PRF.evalOracle
    split_ifs with hl
    · rw [hc k' q.2 hkl hl]
    · rfl
  rw [e1, PMF.map_bind]
  exact congrArg _ (funext fun k' => hB (F k'))

/-- The event of `B` with the key kept in the state. -/
def BEvK (p : Params) {ι κ : ℕ} (F : List Bool → List Bool → List Bool) (j : ℕ)
    (r : List Bool × Option ((Circuit × List Bool × HR p ι κ) × List Bool)) : Prop :=
  ∃ s k', r.2 = some (s, k') ∧ BEv p F j (F k') (r.1, some s)

theorem BEv_some {p : Params} {ι κ : ℕ} {F : List Bool → List Bool → List Bool} {j : ℕ}
    {h : List Bool → List Bool} (Y : List Bool) (f : Circuit) (x : List Bool) (σ : HR p ι κ) :
    BEv p F j h (Y, some (f, x, σ)) ↔ ∃ t < p.outputs,
      (outW f t ≠ j ∧ ForgeAt p f x σ.1 Y t) ∨ (outW f t = j ∧ TestAt p ι κ F h Y t) := by
  constructor
  · rintro ⟨f', x', σ', he, hr⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3⟩ := he
    subst h1 h2 h3
    exact hr
  · intro hr
    exact ⟨f, x, σ, rfl, hr⟩

theorem BEv_none {p : Params} {ι κ : ℕ} {F : List Bool → List Bool → List Bool} {j : ℕ}
    {h : List Bool → List Bool} (Y : List Bool) :
    ¬ BEv (ι := ι) (κ := κ) p F j h (Y, none) := by
  rintro ⟨f, x, σ, he, -⟩
  cases he

theorem BEvK_some {p : Params} {ι κ : ℕ} {F : List Bool → List Bool → List Bool} {j : ℕ}
    (Y : List Bool) (s : Circuit × List Bool × HR p ι κ) (k' : List Bool) :
    BEvK p F j (Y, some (s, k')) ↔ BEv p F j (F k') (Y, some s) := by
  constructor
  · rintro ⟨s', k'', he, hr⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    subst h1 h2
    exact hr
  · intro hr
    exact ⟨s, k', rfl, hr⟩

/-- The event of `B` does not read the inactive key of wire `j`. -/
theorem BEv_setKey {p : Params} {ι κ : ℕ} {F : List Bool → List Bool → List Bool}
    (j : Fin (nW p)) {h : List Bool → List Bool} (Y : List Bool) (f : Circuit) (x : List Bool)
    (σ : HR p ι κ) (u : Bool) (y : Fin κ → Bool) :
    BEv p F j h (Y, some (f, x, setKey j u σ y)) ↔ BEv p F j h (Y, some (f, x, σ)) := by
  rw [BEv_some, BEv_some]
  have : ∀ t, outW f t ≠ j → (ForgeAt p f x (setKey j u σ y).1 Y t ↔ ForgeAt p f x σ.1 Y t) := by
    intro t hne
    unfold ForgeAt
    rw [kOf_setKey]
    rintro ⟨h1, -⟩
    exact hne h1
  constructor
  · rintro ⟨t, ht, ⟨hne, hfa⟩ | hT⟩
    · exact ⟨t, ht, Or.inl ⟨hne, (this t hne).mp hfa⟩⟩
    · exact ⟨t, ht, Or.inr hT⟩
  · rintro ⟨t, ht, ⟨hne, hfa⟩ | hT⟩
    · exact ⟨t, ht, Or.inl ⟨hne, (this t hne).mpr hfa⟩⟩
    · exact ⟨t, ht, Or.inr hT⟩

/-- **Real side**: `Pr_{hyb j}[ForgeE] ≤ Pr[B → 1 | real PRF]`. -/
theorem auth_real_side {p : Params} {ι κ k : ℕ} {F : List Bool → List Bool → List Bool}
    {A B : Machine 1} {j : Fin (nW p)} (g : Impl PRF.sig) (hc : PRFComputes (prfParams k κ ι) g F)
    (hB : AuthReductionLaw p ι κ F k A B j) :
    prob (runS p A (ansH p ι κ F j)) (ForgeE p) ≤
      outputsOne (PRF.prfExp (prfParams k κ ι) (PRF.realFun (prfParams k κ ι) g) B) := by
  rw [outputsOne_eq_map, auth_real_law g hc hB]
  -- keep the key in the state
  let ansK : List Bool → Circuit → List Bool →
      PMF (List Bool × ((Circuit × List Bool × HR p ι κ) × List Bool)) := fun k' f x =>
    (unif (HR p ι κ)).map fun σ => (stepView p ι κ F f (val f x) j (F k') σ, ((f, x, σ), k'))
  have e1 : ∀ k', (runS p A (ansS p ι κ F j (F k'))).map (bitW (BEv p F j (F k'))) =
      (runS p A (ansK k')).map (bitW (BEvK p F j)) := by
    intro k'
    rw [← runS_mapState p A (ansS p ι κ F j (F k')) (ansK k') (fun s => (s, k'))
      (fun f x _ _ => by unfold ansS; rw [PMF.map_comp]; rfl), PMF.map_comp]
    congr 1
    funext r
    rcases r with ⟨Y, _ | s⟩
    · simp only [Function.comp_apply, Option.map_none, bitW]
      rw [if_neg (BEv_none Y), if_neg]
      rintro ⟨s, k'', he, -⟩
      cases he
    · exact bitW_congr _ _ _ _ (BEvK_some Y s k').symm
  simp only [e1]
  rw [← PMF.map_bind, defer_runS]
  -- the key is the inactive key of wire `j`
  let φ : (Circuit × List Bool × HR p ι κ) × List Bool →
      (Circuit × List Bool × HR p ι κ) × List Bool :=
    fun s => ((s.1.1, s.1.2.1, setKey j (!val s.1.1 s.1.2.1 j) s.1.2.2 fun _ => false), s.2)
  have hφ : bitW (BEvK p F j) ∘ (fun r => (r.1, r.2.map φ)) = bitW (BEvK p F j) := by
    funext r
    rcases r with ⟨Y, _ | ⟨⟨f, x, σ⟩, k'⟩⟩
    · rfl
    · exact bitW_congr _ _ _ _ ((BEvK_some _ _ _).trans ((BEv_setKey j Y f x σ _ _).trans
        (BEvK_some _ _ _).symm))
  rw [← hφ, ← PMF.map_comp]
  let χ : Circuit × List Bool × HR p ι κ → (Circuit × List Bool × HR p ι κ) × List Bool :=
    fun s => ((s.1, s.2.1, setKey j (!val s.1 s.2.1 j) s.2.2 fun _ => false),
      kOf s.2.2.1 j (!val s.1 s.2.1 j))
  have e2 : (runS p A (fun f x => (uniformWord κ).bind fun k' => ansK k' f x)).map
      (fun r => (r.1, r.2.map φ)) = (runS p A (ansH p ι κ F j)).map (fun r => (r.1, r.2.map χ)) := by
    rw [runS_mapState p A _ _ φ (fun f x _ _ => rfl), runS_mapState p A _ _ χ (fun f x _ _ => rfl)]
    apply runS_congr
    intro f x hf hx
    have hu : uniformWord κ = (unif (Fin κ → Bool)).map List.ofFn := rfl
    unfold ansH
    rw [PMF.map_comp, PMF.map_bind]
    have hr := unif_resample (fun σ : HR p ι κ => σ.1.2 j (!val f x j)) (setKey j (!val f x j))
      (fun σ y => by simp [setKey]) (fun σ => by simp [setKey]) (fun σ y y' => by simp [setKey])
      (fun σ y => (stepView p ι κ F f (val f x) j (F (List.ofFn y)) σ,
        ((f, x, setKey j (!val f x j) σ fun _ => false), List.ofFn y)))
      (fun σ y y' => by
        simp only [Prod.mk.injEq]
        refine ⟨stepView_indep p ι κ F f (val f x) (consistent_val' f hx) j _ σ y', ?_⟩
        simp [setKey])
    have e3 : ∀ k', (ansK k' f x).map (fun c => (c.1, φ c.2)) =
        (unif (HR p ι κ)).map fun σ => (stepView p ι κ F f (val f x) j (F k') σ,
          ((f, x, setKey j (!val f x j) σ fun _ => false), k')) := by
      intro k'
      simp only [ansK]
      rw [PMF.map_comp]
      rfl
    simp only [e3]
    rw [hu, PMF.bind_map]
    show ((unif (Fin κ → Bool)).bind fun y => (unif (HR p ι κ)).map fun σ =>
      (stepView p ι κ F f (val f x) j (F (List.ofFn y)) σ,
        ((f, x, setKey j (!val f x j) σ fun _ => false), List.ofFn y))) = _
    rw [hr]
    congr 1
    funext σ
    simp only [Function.comp_apply, χ]
    have hk : List.ofFn (σ.1.2 j (!val f x j)) = kOf σ.1 j (!val f x j) := by
      simp [kOf, j.isLt]
    rw [hk, stepView_real_pt]
  rw [e2, PMF.map_comp, PMF.toOuterMeasure_map_apply]
  unfold prob
  refine ENNReal.toReal_mono ?_ (PMF.toOuterMeasure_mono _ ?_)
  · rw [PMF.toOuterMeasure_apply]
    exact PMF.tsum_coe_indicator_ne_top _ _
  · rintro ⟨Y, st⟩ ⟨⟨f, x, σ, hst, t, ht, hfa⟩, -⟩
    simp only at hst
    subst hst
    show bitW (BEvK p F j) (Y, some (χ (f, x, σ))) = [true]
    rw [bitW_eq_true, BEvK_some, BEv_setKey, BEv_some]
    refine ⟨t, ht, ?_⟩
    by_cases hj : outW f t = j
    · refine Or.inr ⟨hj, ?_⟩
      unfold TestAt
      unfold ForgeAt at hfa
      rw [hfa, hj]
      exact ⟨length_kOf σ.1 j.isLt _, rfl⟩
    · exact Or.inl ⟨hj, hfa⟩

/-! ### Ideal side -/

/-- Step `i` reads its oracle function only at the points of the gates. -/
theorem stepView_congr_h (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (hf : IsCircuit p f) (v : ℕ → Bool) (i : ℕ) (h h' : List Bool → List Bool)
    (hh : ∀ k < p.gates, ∀ a b pos, h (pt ι k a b pos) = h' (pt ι k a b pos)) (σ : HR p ι κ) :
    stepView p ι κ F f v i h σ = stepView p ι κ F f v i h' σ := by
  unfold stepView viewW
  have htab : tables ι p.inputs (rOf σ.1) (maskS F v i h σ) (tokOf (rOf σ.1) (kOf σ.1)) (idl v i) 0
      f.gates = tables ι p.inputs (rOf σ.1) (maskS F v i h' σ) (tokOf (rOf σ.1) (kOf σ.1))
        (idl v i) 0 f.gates := by
    apply tables_congr
    intro k hk a b
    have hk' : k < p.gates := hf.1 ▸ hk
    have hm : ∀ w u pos, maskS F v i h σ w u (pt ι k a b pos) =
        maskS F v i h' σ w u (pt ι k a b pos) := by
      intro w u pos
      unfold maskS
      split_ifs
      · exact hh k hk' a b pos
      · rfl
    simp only [Nat.zero_add]
    unfold row
    simp only [hm]
  rw [htab]

/-- Step `i` does not read the random function of wire `i` in the hybrid randomness. -/
theorem stepView_update_rf (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (v : ℕ → Bool) (i : Fin (nW p)) (h : List Bool → List Bool) (σ : HR p ι κ)
    (y : Fn ι κ) :
    stepView p ι κ F f v i h (σ.1, Function.update σ.2 i y) = stepView p ι κ F f v i h σ := by
  unfold stepView
  congr 1
  funext w u z
  unfold maskS maskH
  by_cases hwu : w = i.val ∧ u = !v i
  · rw [if_pos hwu, if_pos hwu]
  · rw [if_neg hwu, if_neg hwu]
    by_cases hid : idl v i w u = true
    · rw [if_pos hid, if_pos hid]
      have hw : w < i.val := by simp [idl] at hid; exact hid.2
      unfold rfOf
      split_ifs with h
      · simp only
        rw [Function.update_of_ne]
        intro he; rw [← he] at hw; simp at hw
      · rfl
    · rw [if_neg hid, if_neg hid]

/-- **Step `j` with a uniform random function is hybrid `j + 1`**, with the garbling randomness
kept. -/
theorem stepAns_ideal_keys (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (x : List Bool) (hF : FLen ι κ F) (hf : IsCircuit p f) (hs : p.gates ≤ 2 ^ ι)
    (j : Fin (nW p)) :
    ((unif (Fn ι κ)).bind fun R => (unif (HR p ι κ)).map fun σ =>
        (stepView p ι κ F f (val f x) j (rfW R) σ, (f, x, σ.1))) =
      (unif (HR p ι κ)).map fun σ => (hybView p ι κ F f (val f x) (j + 1) σ, (f, x, σ.1)) := by
  rw [unif_resample (fun σ : HR p ι κ => σ.2 j) (fun σ y => (σ.1, Function.update σ.2 j y))
    (fun σ y => by simp) (fun σ => by simp) (fun σ x y => by simp)
    (fun σ R => (stepView p ι κ F f (val f x) j (rfW R) σ, (f, x, σ.1)))
    (fun σ R y => by simp only [stepView_update_rf])]
  have : (fun σ : HR p ι κ => (hybView p ι κ F f (val f x) (j + 1) σ, (f, x, σ.1))) =
      (fun σ : HR p ι κ => (stepView p ι κ F f (val f x) j (rfW (σ.2 j)) σ, (f, x, σ.1))) ∘
        shiftEquiv p ι κ f (val f x) j j := by
    funext σ
    simp only [Function.comp_apply]
    rw [stepView_shift p ι κ F f (val f x) hF hf hs j σ]
    rfl
  rw [this, unif_map_equiv]

/-- The run of `B` against a random function, as the average over the function. -/
theorem auth_ideal_law {p : Params} {ι κ k : ℕ} {F : List Bool → List Bool → List Bool}
    {A B : Machine 1} {j : Fin (nW p)} (hB : AuthReductionLaw p ι κ F k A B j) :
    (PRF.prfExp (prfParams k κ ι) (PRF.idealFun (prfParams k κ ι)) B).map Prod.fst =
      (unif (Fn ι κ)).bind fun R => (runS p A (ansS p ι κ F j (rfW R))).map
        (bitW (BEv p F j (rfW R))) := by
  unfold PRF.prfExp PRF.idealFun
  rw [PMF.bind_map]
  show PMF.map Prod.fst ((unif (Fn ι κ)).bind fun R => B.runWith (PRF.evalOracle (ι + 3) fun z =>
      PMF.pure (rfW R z)) (PRF.paramsWord (prfParams k κ ι)) ()) = _
  rw [PMF.map_bind]
  exact congrArg _ (funext fun R => hB (rfW R))

theorem wordFun_pt_ne {p : Params} {ι : ℕ} (hs : p.gates < 2 ^ ι) {k : ℕ} (hk : k < p.gates)
    (a b pos : Bool) : PRF.wordFun (ι + 3) (pt ι k a b pos) ≠ PRF.wordFun (ι + 3) (zStar p ι) := by
  intro h
  have h1 := congrArg PRF.funWord h
  have e1 : ∀ z : List Bool, z.length = ι + 3 → PRF.funWord (PRF.wordFun (ι + 3) z) = z := by
    intro z hz
    rw [← hz]
    exact PRF.funWord_wordFun z
  rw [e1 _ (length_pt _ _ _ _ _), e1 (zStar p ι) (by unfold zStar; exact length_pt _ _ _ _ _)] at h1
  unfold zStar at h1
  have := (pt_injective (by omega) hs h1).1
  omega

/-- **Ideal side**: `Pr[B → 1 | random function] ≤ Pr_{hyb j+1}[ForgeE] + k · 2^{-(κ+1)}`. -/
theorem auth_ideal_side_enn {p : Params} {ι κ k : ℕ} {F : List Bool → List Bool → List Bool}
    {A B : Machine 1} {j : Fin (nW p)} (hF : FLen ι κ F) (hs : p.gates < 2 ^ ι)
    (hB : AuthReductionLaw p ι κ F k A B j) :
    ((PRF.prfExp (prfParams k κ ι) (PRF.idealFun (prfParams k κ ι)) B).map Prod.fst).toOuterMeasure
        {y | y = [true]} ≤
      (runS p A (ansH p ι κ F (j + 1))).toOuterMeasure {r | ForgeE p r} +
        p.outputs * ((2 : ENNReal) ^ (κ + 1))⁻¹ := by
  rw [auth_ideal_law hB]
  set M := (unif (Fn ι κ)).bind fun R => (runS p A (ansS p ι κ F j (rfW R))).map fun r => (r, R)
    with hM
  have e0 : ((unif (Fn ι κ)).bind fun R => (runS p A (ansS p ι κ F j (rfW R))).map
      (bitW (BEv p F j (rfW R)))) = M.map fun q => bitW (BEv p F j (rfW q.2)) q.1 := by
    rw [hM, PMF.map_bind]
    congr 1
    funext R
    rw [PMF.map_comp]
    rfl
  rw [e0, PMF.toOuterMeasure_map_apply]
  let NE : List Bool × Option (Circuit × List Bool × HR p ι κ) → Prop := fun r =>
    ∃ f x σ, r.2 = some (f, x, σ) ∧ ∃ t < p.outputs, outW f t ≠ j ∧ ForgeAt p f x σ.1 r.1 t
  let TE : (List Bool × Option (Circuit × List Bool × HR p ι κ)) × Fn ι κ → Prop := fun q =>
    ∃ t < p.outputs, ∃ f x σ, q.1.2 = some (f, x, σ) ∧ outW f t = j ∧
      F (tokAt p q.1.1 t).tail (zStar p ι) = List.ofFn (q.2 (PRF.wordFun (ι + 3) (zStar p ι)))
  have hsub : (fun q => bitW (BEv p F j (rfW q.2)) q.1) ⁻¹' {y | y = [true]} ⊆
      {q | NE q.1} ∪ {q | TE q} := by
    rintro ⟨⟨Y, st⟩, R⟩ hq
    simp only [Set.mem_preimage, Set.mem_setOf_eq, bitW_eq_true] at hq
    obtain ⟨f, x, σ, hst, t, ht, hor⟩ := hq
    rcases hor with ⟨hne, hfa⟩ | ⟨hj, hT⟩
    · exact Or.inl ⟨f, x, σ, hst, t, ht, hne, hfa⟩
    · exact Or.inr ⟨t, ht, f, x, σ, hst, hj, hT.2⟩
  refine (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans
    (add_le_add ?_ ?_))
  · -- the keys: hybrid `j + 1`
    have e1 : M.toOuterMeasure {q | NE q.1} = (M.map Prod.fst).toOuterMeasure {r | NE r} := by
      rw [PMF.toOuterMeasure_map_apply]; rfl
    have e2 : M.map Prod.fst = (unif (Fn ι κ)).bind fun R => runS p A (ansS p ι κ F j (rfW R)) := by
      rw [hM, PMF.map_bind]
      congr 1
      funext R
      rw [PMF.map_comp]
      exact PMF.map_id _
    rw [e1, e2, defer_runS]
    let ψ1 : Circuit × List Bool × HR p ι κ → Circuit × List Bool × Rand p κ :=
      fun s => (s.1, s.2.1, s.2.2.1)
    let NE1 : List Bool × Option (Circuit × List Bool × Rand p κ) → Prop := fun r =>
      ∃ f x ρ, r.2 = some (f, x, ρ) ∧ ∃ t < p.outputs, outW f t ≠ j ∧ ForgeAt p f x ρ r.1 t
    have hNE : {r | NE r} = (fun r => (r.1, r.2.map ψ1)) ⁻¹' {r | NE1 r} := by
      ext ⟨Y, st⟩
      rcases st with _ | ⟨f, x, σ⟩
      · simp [NE, NE1]
      · simp [NE, NE1, ψ1]
    rw [hNE, ← PMF.toOuterMeasure_map_apply]
    rw [runS_mapState p A _ _ ψ1 (fun f x _ _ => rfl)]
    have e3 : runS p A (fun f x => PMF.map (fun c => (c.1, ψ1 c.2))
        ((unif (Fn ι κ)).bind fun R => ansS p ι κ F j (rfW R) f x)) =
        (runS p A (ansH p ι κ F (j + 1))).map (fun r => (r.1, r.2.map ψ1)) := by
      rw [runS_mapState p A _ _ ψ1 (fun f x _ _ => rfl)]
      apply runS_congr
      intro f x hf hx
      rw [PMF.map_bind]
      unfold ansS ansH
      simp only [PMF.map_comp]
      exact stepAns_ideal_keys p ι κ F f x hF hf hs.le j
    rw [e3, PMF.toOuterMeasure_map_apply]
    apply PMF.toOuterMeasure_mono
    rintro ⟨Y, st⟩ ⟨hn, -⟩
    rcases st with _ | ⟨f, x, σ⟩
    · obtain ⟨f', x', ρ, he, -⟩ := hn
      cases he
    · obtain ⟨f', x', ρ, he, t, ht, -, hfa⟩ := hn
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, ψ1] at he
      obtain ⟨h1, h2, h3⟩ := he
      subst h1 h2 h3
      exact ⟨f, x, σ, rfl, t, ht, hfa⟩
  · -- the test: `h(z*)` is a fresh uniform value
    let yS := PRF.wordFun (ι + 3) (zStar p ι)
    have e4 : M.toOuterMeasure {q | TE q} =
        ((unif (Fn ι κ)).bind fun R => (runS p A (ansS p ι κ F j (rfW R))).map
          fun r => (r, R yS)).toOuterMeasure
          {q | ∃ t < p.outputs, ∃ f x σ, q.1.2 = some (f, x, σ) ∧ outW f t = j ∧
            F (tokAt p q.1.1 t).tail (zStar p ι) = List.ofFn q.2} := by
      have : ((unif (Fn ι κ)).bind fun R => (runS p A (ansS p ι κ F j (rfW R))).map
          fun r => (r, R yS)) = M.map fun q => (q.1, q.2 yS) := by
        rw [hM, PMF.map_bind]
        congr 1
        funext R
        rw [PMF.map_comp]
        rfl
      rw [this, PMF.toOuterMeasure_map_apply]
      rfl
    rw [e4]
    refine unif_guess (fun R : Fn ι κ => R yS) (fun R t => Function.update R yS t)
      (fun R t => by simp) (fun R => by simp) (fun R t t' => by simp)
      (fun R => runS p A (ansS p ι κ F j (rfW R))) (fun R t => ?_)
      (fun r (y : Fin (κ + 1) → Bool) => ∃ t < p.outputs, ∃ f x σ, r.2 = some (f, x, σ) ∧
        outW f t = j ∧ F (tokAt p r.1 t).tail (zStar p ι) = List.ofFn y) _ (fun r => ?_)
    · apply runS_congr
      intro f x hf hx
      unfold ansS
      congr 1
      funext σ
      rw [stepView_congr_h p ι κ F f hf (val f x) j (rfW (Function.update R yS t)) (rfW R) ?_ σ]
      intro k hk a b pos
      unfold rfW
      rw [Function.update_of_ne (wordFun_pt_ne hs hk a b pos)]
    · refine toOuterMeasure_exists_lt_le _ _ _ _ fun t ht => ?_
      refine le_trans (PMF.toOuterMeasure_mono _ ?_)
        (unif_ofFn_le (κ + 1) (F (tokAt p r.1 t).tail (zStar p ι)))
      rintro y ⟨⟨f, x, σ, -, -, hy⟩, -⟩
      exact hy

end Foundations.Yao
