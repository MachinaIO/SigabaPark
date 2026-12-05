import Definitions.Def_Foundations_CoinLog_StopRun
import Definitions.Def_Foundations_SchnorrID_TwoPass

/-!
# Schnorr identification: the closed two-pass simulator, reduced to a simulation and a finisher

Boneh–Shoup (v0.6), proof of Theorem 19.1 (pp. 757–760), under the satisfiable laws `LawsC`.
`Foundations.SchnorrID.twoPassClosed_exists` asks, for every impersonator `A : Machine 3`, for a
closed fair-coin machine `N` (`A` with its challenger inlined), a stop predicate on its states, a
clock `T` and a finisher `F`, such that the two-pass experiment of `N` (`CoinLog.twoPassC`,
log and replay) followed by `F` on the two outputs dominates the law-level two-pass experiment
`twoPassOutC` of `A`. This file splits that requirement into two independent ones and proves that
together they give the domination (`twoPassOutC_le_of_closedSim`):

* **`ClosedSim`** (the simulation, a property of `N, stop, T` alone): a *coupling* `J` of the split
  run of `A` against the recording challenger (`Split.splitRun` of `recO (orec …) stopQ`, first
  marginal) with the stopped run of `N` (`CoinLog.stopRun`, second marginal) such that from every
  coupled pair, for every *won data* `v = (c, z)` (the challenge and the recorded response of a won
  pass, `wd`), the probability that `A`'s continuation (`Split.resume`) ends with the won data `v`
  is at most the probability that `N`'s continuation (`CoinLog.contLaw`, the clock left) outputs a
  word that decodes to `v` (`wdec`: `encodeTuple [c, z]`). Equality is the exact simulation; the
  inequality also allows the domination cut of `Def_Foundations_SchnorrIDC_SimOracle` (long finish
  queries answered by `[]`), which only adds won runs.
* **`FinSpec`** (the finisher, a property of `F` alone): on `encodeTuple [o, o']` where `o, o'`
  decode to won data `(c, z), (c', z')` with `c ≠ c'` challenges of `ℓ` bits and `z, z'` encodings
  of scalars `< q`, `F` outputs `extWord P c z c' z'` with probability `1`.

The proof: `twoPassOutC` is one split and two independent continuations (`RewindKit.twoPass_eq`,
with `recO_invR`, `recO_det`), and so is the two-pass experiment of `N`
(`CoinLog.twoPassC_eq_stopRun`); both are integrated against the coupling `J`; per coupled pair,
`finC` only depends on the won data of the two passes (`finC_eq`), the won data of `A`'s
continuation are good (`good_of_resume`, from `acc_of_answerC`: a won pass records an accepting
response, hence a scalar `< q`), and the domination of the two marginals gives the domination of
the independent pair.
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo DLog NumberKit Schnorr Cslib Turing MultiTapeMachine RewindKit CoinLog
open scoped ENNReal

/-! ### Won data -/

/-- **The won data** of a pass end: the recorded challenge and response if the pass is won with a
recorded attempt answer. -/
noncomputable def wd (x : PassEnd) : Option (List Bool × List Bool) :=
  match x.2.2 with
  | some r => if x.2.1.1.won then some (chOf r, x.2.1.2.getD []) else none
  | none => none

/-- The won data written by a closed simulator: `encodeTuple [c, z]`. -/
noncomputable def wdec (o : List Bool) : Option (List Bool × List Bool) :=
  match decodeArgs 2 o with
  | some [c, z] => some (c, z)
  | _ => none

theorem wdec_encodeTuple (c z : List Bool) : wdec (encodeTuple [c, z]) = some (c, z) := by
  rw [wdec, show (2 : ℕ) = [c, z].length from rfl, decodeArgs_encodeTuple']

variable (P : ZpParams)

/-- `finC` in terms of won data. -/
noncomputable def finD (u u' : Option (List Bool × List Bool)) : Option (List Bool) :=
  match u, u' with
  | some (c, z), some (c', z') => if c != c' then some (extWord P c z c' z') else none
  | _, _ => none

theorem finC_eq (x x' : PassEnd) : finC P x x' = finD P (wd x) (wd x') := by
  obtain ⟨a, ⟨s, zr⟩, r⟩ := x
  obtain ⟨a', ⟨s', zr'⟩, r'⟩ := x'
  rcases r with _ | r <;> rcases r' with _ | r' <;>
    cases hw : s.won <;> cases hw' : s'.won <;> simp [finC, wd, finD, hw, hw']

/-- Good won data: a challenge of `ℓ` bits and the encoding of a scalar `< q`. -/
def GoodV (ℓ : ℕ) (v : List Bool × List Bool) : Prop :=
  v.1.length = ℓ ∧ ∃ a, a < P.q ∧ v.2 = sc P a

/-! ### The two requirements -/

/-- **The closed simulation**: a coupling of the split run of `A` (against `O`, stopping test
`stopR stopQ`, from `s₀`) with the stopped run of `N` (from `cfg` with the clock `T`), under which
the won data of `N`'s continuation dominate those of `A`'s. -/
def ClosedSim {k n : ℕ} {x : List Bool}
    (O : Q3 → StateT (RState × Option (List Bool)) PMF (List Bool))
    (prog : Split.Prog Q3 (List Bool) (List Bool)) (s₀ : RState × Option (List Bool))
    (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ)
    (cfg : Config k Bool (Fin n) Empty x) : Prop :=
  ∃ J : PMF (Split.Outcome Q3 (List Bool) (RState × Option (List Bool)) (List Bool) ×
      (Config k Bool (Fin n) Empty x × ℕ)),
    J.map Prod.fst = Split.splitRun O (stopR stopQ) prog s₀ ∧
    J.map Prod.snd = stopRun N stop T cfg ∧
    ∀ z ∈ J.support, ∀ v, ((Split.resume O z.1).map wd) (some v) ≤
      ((contLaw N z.2.2 z.2.1).map fun y => wdec y.tapes.output) (some v)

/-- **The finisher**: on two won data with distinct good challenges and good responses, `F`
outputs the extracted word. -/
def FinSpec (ℓ : ℕ) (F : Machine) : Prop :=
  ∀ (o o' c z c' z' : List Bool), wdec o = some (c, z) → wdec o' = some (c', z') →
    GoodV P ℓ (c, z) → GoodV P ℓ (c', z') → c ≠ c' →
    F.run (encodeTuple [o, o']) (extWord P c z c' z') = 1

/-! ### The won data of `A`'s continuations are good -/

variable {P}

theorem good_of_resume {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig} (hl : LawsC P p ℓ t impl)
    (A : Machine 3) (α : ℕ)
    (o : Split.Outcome Q3 (List Bool) (RState × Option (List Bool)) (List Bool))
    (ho : o ∈ (Split.splitRun (recO (orec p impl (vkOf P α) (sc P α)) stopQ) (stopR stopQ)
      (progOf p A (vkOf P α)) (({}, none), none)).support)
    (x : PassEnd) (hx : x ∈ (Split.resume (recO (orec p impl (vkOf P α) (sc P α)) stopQ) o).support)
    (v : List Bool × List Bool) (hv : wd x = some v) : GoodV P ℓ v := by
  rw [splitRun_recO, PMF.support_map] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  rcases o' with ⟨a, s⟩ | ⟨q, s, k⟩
  · simp only [liftO, Split.resume, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    simp [wd] at hv
  · obtain ⟨h0, hst⟩ := inv_of_inr p impl _ _ _ q s k ho'
    simp only [liftO] at hx
    rw [resume_recO_inr (orec p impl (vkOf P α) (sc P α)) stopQ q s k hst,
      orec_stopC hl α (sc P α) q s h0 hst, PMF.bind_map] at hx
    simp only [PMF.mem_support_bind_iff, Function.comp_apply, PMF.support_map,
      Set.mem_image] at hx
    obtain ⟨c, -, x0, hx0, rfl⟩ := hx
    simp only [wd] at hv
    cases hw : x0.2.1.won
    · simp [hw] at hv
    · simp only [hw, ite_true, Option.some.injEq] at hv
      subst hv
      obtain ⟨z, hz, hacc⟩ := acc_of_answerC hl α _ q s k ho' c x0 hx0 hw
      obtain ⟨a, b, haq, -, hza, -, -⟩ := hacc
      refine ⟨by simp [chOf_ansF], a, haq, ?_⟩
      simp [hz, hza]

/-! ### Sums against image laws -/

theorem map_apply_tsum {X Y : Type} (μ : PMF X) (f : X → Y) (y : Y) [∀ x, Decidable (f x = y)] :
    (μ.map f) y = ∑' x, μ x * (if f x = y then 1 else 0) := by
  rw [PMF.map_apply]
  refine tsum_congr fun x => ?_
  by_cases h : f x = y
  · simp [h]
  · simp [h, Ne.symm h]

theorem tsum_map_mul {X U : Type} (μ : PMF X) (f : X → U) (H : U → ℝ≥0∞) :
    ∑' u, (μ.map f) u * H u = ∑' x, μ x * H (f x) := by
  simp only [PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (f x)]
  · simp
  · intro u hu
    simp [hu]

theorem bind_apply_le {X Y Y' : Type} (J : PMF X) (f : X → PMF Y) (g : X → PMF Y') (y : Y)
    (y' : Y') (h : ∀ z ∈ J.support, f z y ≤ g z y') : (J.bind f) y ≤ (J.bind g) y' := by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ J.support
  · exact mul_le_mul' le_rfl (h z hz)
  · rw [PMF.mem_support_iff, not_not] at hz
    simp [hz]

/-! ### The domination for one coupled pair -/

open Classical in
/-- The event of the finisher: two good won data with distinct challenges, extracting `w`. -/
def CondW (ℓ : ℕ) (w : List Bool) (u u' : Option (List Bool × List Bool)) : Prop :=
  ∃ v v', u = some v ∧ u' = some v' ∧ GoodV P ℓ v ∧ GoodV P ℓ v' ∧ finD P u u' = some w

open Classical in
theorem pair_le {X Y : Type} (ℓ : ℕ) (w : List Bool) (μ : PMF X) (fx : X → Option (List Bool × List Bool))
    (ν : PMF Y) (gy : Y → Option (List Bool × List Bool)) (G : Y → Y → PMF (List Bool))
    (hgood : ∀ v, (μ.map fx) (some v) ≠ 0 → GoodV P ℓ v)
    (hdom : ∀ v, (μ.map fx) (some v) ≤ (ν.map gy) (some v))
    (hG : ∀ y y', CondW (P := P) ℓ w (gy y) (gy y') → G y y' w = 1) :
    (μ.bind fun x => μ.map fun x' => finD P (fx x) (fx x')) (some w) ≤
      (ν.bind fun y => ν.bind fun y' => G y y') w := by
  set a := μ.map fx with ha
  set b := ν.map gy with hb
  -- the left side, in terms of the image law `a`
  have hL : (μ.bind fun x => μ.map fun x' => finD P (fx x) (fx x')) =
      a.bind fun u => a.map fun u' => finD P u u' := by
    rw [ha, PMF.bind_map]
    congr 1; funext x
    simp only [Function.comp_apply, PMF.map_comp]
    rfl
  rw [hL, PMF.bind_apply]
  simp_rw [map_apply_tsum a (fun u' => finD P _ u') (some w)]
  -- the right side, bounded below by the event `CondW`
  have hR : ∑' u, b u * ∑' u', b u' * (if CondW (P := P) ℓ w u u' then 1 else 0) ≤
      (ν.bind fun y => ν.bind fun y' => G y y') w := by
    rw [hb, tsum_map_mul ν gy (fun u => ∑' u', (ν.map gy) u' *
      (if CondW (P := P) ℓ w u u' then 1 else 0)), PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl ?_
    rw [tsum_map_mul ν gy (fun u' => if CondW (P := P) ℓ w (gy y) u' then 1 else 0),
      PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun y' => mul_le_mul' le_rfl ?_
    split_ifs with hc
    · rw [hG y y' hc]
    · simp
  refine le_trans ?_ hR
  refine ENNReal.tsum_le_tsum fun u => ?_
  rcases u with _ | v
  · simp [finD]
  · by_cases hav : a (some v) = 0
    · simp [hav]
    refine mul_le_mul' (hdom v) (ENNReal.tsum_le_tsum fun u' => ?_)
    rcases u' with _ | v'
    · simp [finD]
    · by_cases hav' : a (some v') = 0
      · simp [hav']
      refine mul_le_mul' (hdom v') ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨v, v', rfl, rfl, hgood v hav, hgood v' hav', h1⟩ h2
      · simp
      · exact le_rfl

/-! ### The domination -/

/-- **A closed simulation and a finisher give the domination** required by
`Foundations.SchnorrID.twoPassClosed_exists`. -/
theorem twoPassOutC_le_of_closedSim {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}
    (hl : LawsC P p ℓ t impl) (A : Machine 3) (α : ℕ) {k n : ℕ} (N : MultiTapePTM k Bool (Fin n))
    (stop : Fin n → Bool) (T : ℕ) (F : Machine)
    (hsim : ClosedSim (recO (orec p impl (vkOf P α) (sc P α)) stopQ) (progOf p A (vkOf P α))
      (({}, none), none) N stop T (N.initialConfig (P.elt α)))
    (hF : FinSpec P ℓ F) (w : List Bool) :
    twoPassOutC P p impl A α (some w) ≤
      ((twoPassC N stop T (N.initialConfig (P.elt α))).bind fun cc =>
        F.run (encodeTuple [cc.1.tapes.output, cc.2.tapes.output])) w := by
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := hsim
  set O := recO (orec p impl (vkOf P α) (sc P α)) stopQ with hO
  have hL : twoPassOutC P p impl A α = J.bind fun z =>
      (Split.resume O z.1).bind fun x => (Split.resume O z.1).map fun x' => finC P x x' := by
    rw [twoPassOutC, twoPass_eq O (stopR stopQ) InvR (recO_invR _ _) (recO_det _ _) _ _
      ⟨⟨rfl, rfl, rfl⟩, rfl⟩, ← hJ1, PMF.bind_map, PMF.map_bind]
    congr 1; funext z
    simp only [Function.comp_apply, PMF.map_bind, PMF.map_comp]
    rfl
  have hR : twoPassC N stop T (N.initialConfig (P.elt α)) =
      J.bind fun z => pairLaw N z.2.2 z.2.1 := by
    rw [twoPassC_eq_stopRun, ← hJ2, PMF.bind_map]
    rfl
  rw [hL, hR, PMF.bind_bind]
  refine bind_apply_le J _ _ _ _ fun z hz => ?_
  have hz1 : z.1 ∈ (Split.splitRun O (stopR stopQ) (progOf p A (vkOf P α))
      (({}, none), none)).support := by
    rw [← hJ1, PMF.support_map]; exact ⟨z, hz, rfl⟩
  have hpair : (pairLaw N z.2.2 z.2.1).bind (fun cc =>
      F.run (encodeTuple [cc.1.tapes.output, cc.2.tapes.output])) =
      (contLaw N z.2.2 z.2.1).bind fun y => (contLaw N z.2.2 z.2.1).bind fun y' =>
        F.run (encodeTuple [y.tapes.output, y'.tapes.output]) := by
    rw [pairLaw, PMF.bind_bind]
    congr 1; funext y
    rw [PMF.bind_map]
    rfl
  rw [hpair]
  simp_rw [finC_eq]
  refine pair_le ℓ w (Split.resume O z.1) wd (contLaw N z.2.2 z.2.1)
    (fun y => wdec y.tapes.output)
    (fun y y' => F.run (encodeTuple [y.tapes.output, y'.tapes.output])) ?_ (hJ3 z hz) ?_
  · intro v hv
    rw [← PMF.mem_support_iff, PMF.support_map] at hv
    obtain ⟨x, hx, hxv⟩ := hv
    exact good_of_resume hl A α z.1 hz1 x hx v hxv
  · intro y y' hc
    obtain ⟨⟨c, zz⟩, ⟨c', zz'⟩, h1, h2, g1, g2, hf⟩ := hc
    rw [h1, h2] at hf
    simp only [finD] at hf
    split_ifs at hf with hne
    rw [Option.some.injEq] at hf
    subst hf
    exact hF _ _ c zz c' zz' h1 h2 g1 g2 (by simpa using hne)

end SchnorrID
end Foundations
