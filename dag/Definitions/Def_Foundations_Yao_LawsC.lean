import Definitions.Def_Foundations_Impl_Yao_AuthGames
import Definitions.Def_Foundations_Impl_Yao_Bits
import Definitions.Def_Foundations_PRFMAC_Machines

/-!
# Realizable input domains for Yao garbling

Encode and Eval receive the data generated for a valid circuit and a declared-length
input. Reverse receives honest decoding data and a declared-length output word.
The authenticity game submits arbitrary forgeries to Decode, so Decode must also
reject malformed and overlong token tuples on honest decoding data. Only its
candidate token tuple is unrestricted. A bounded loader can check the one possible
length of an accepted token tuple before comparing it with the honest token pairs.
-/

namespace Foundations.Yao

open SigabaNeo Garbling Cslib

structure LawsC (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (impl : Impl sig) : Prop where
  garble : ∀ f, IsCircuit p f → Garbling.garble p impl f = garbleLaw p ι κ F f
  encode : ∀ f, IsCircuit p f → ∀ g ∈ (garbleLaw p ι κ F f).support,
    ∀ x, IsInput p x → Garbling.encode p impl g.2.1 x = PMF.pure (encodeFn p g.2.1 x)
  eval : ∀ f, IsCircuit p f → ∀ g ∈ (garbleLaw p ι κ F f).support, ∀ x, IsInput p x →
    Garbling.eval p impl g.1 (encodeFn p g.2.1 x) =
      PMF.pure (evalFn p ι κ F g.1 (encodeFn p g.2.1 x))
  decode : ∀ f, IsCircuit p f → ∀ g ∈ (garbleLaw p ι κ F f).support, ∀ Y,
    Garbling.decode p impl g.2.2 Y = PMF.pure (decodeFn p g.2.2 Y)
  reverse : ∀ f, IsCircuit p f → ∀ g ∈ (garbleLaw p ι κ F f).support, ∀ y : List Bool,
    y.length = p.outputs → Garbling.reverse p impl g.2.2 y = PMF.pure (reverseFn p g.2.2 y)

variable {p : Params} {ι κ : ℕ} {F : List Bool → List Bool → List Bool} {impl : Impl sig}

/-- Every accepted output-token tuple on honest decoding data has exactly this length.
Thus a decoder can reject overlong candidates after reading one bit past the bound. -/
theorem decodeFn_length_guard (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (f : Circuit) (hf : IsCircuit p f) (ρ : Rand p κ) (Y : List Bool)
    (hbad : Y.length ≠ p.outputs * (2 * (κ + 1) + 1)) :
    decodeFn p (garbleFn p ι F f ρ).2.2 Y = [] := by
  unfold decodeFn
  simp only [garbleFn]
  rw [decodeArgs_encodeTuple' _ (by simp [hf.2.2.1]), Option.getD_some]
  cases hY : decodeArgs p.outputs Y with
  | none => rfl
  | some ys =>
    cases hd : decAll (f.outs.map (pairW (tokOf (rOf ρ) (kOf ρ)))) ys with
    | none => simp [hd]
    | some bs =>
      exfalso
      apply hbad
      obtain ⟨hlen,hpick⟩ := decAll_some _ _ _ hd
      obtain ⟨hyl,hyenc⟩ := decodeArgs_some hY
      rw [← hyenc, ← hyl]
      apply Glue.length_encodeTuple_eq
      intro y hy
      obtain ⟨t,ht,rfl⟩ := List.mem_iff_getElem.mp hy
      have hto : t < f.outs.length := by simpa [hlen] using ht
      have hp := hpick t ht
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
        List.getElem?_map, List.getElem?_eq_getElem hto, Option.map_some, Option.getD_some,
        pick_pairW] at hp
      have hwire := hf.2.2.2 f.outs[t] (List.getElem_mem hto)
      rcases hp with h | h <;> rw [h] <;> simp [tokOf, length_kOf ρ hwire]

theorem LawsC.evalLaw (hl : LawsC p ι κ F impl) {f : Circuit} (hf : IsCircuit p f)
    {g : Garbled} (hg : g ∈ (garbleLaw p ι κ F f).support) {x : List Bool} (hx : IsInput p x) :
    Garbling.evalLaw p impl g x = PMF.pure (evalFn p ι κ F g.1 (encodeFn p g.2.1 x)) := by
  unfold Garbling.evalLaw
  rw [hl.encode f hf g hg x hx, PMF.pure_bind, hl.eval f hf g hg x hx]

theorem LawsC.correct (hl : LawsC p ι κ F impl) (hF : FLen ι κ F) : Correct p impl := by
  intro f hf g hg x hx Y hY y hy
  rw [hl.garble f hf] at hg
  have he := hl.evalLaw hf hg hx
  have hd := hl.decode f hf g hg
  rw [garbleLaw, PMF.support_map] at hg
  obtain ⟨ρ, -, rfl⟩ := hg
  rw [he, PMF.support_pure, Set.mem_singleton_iff, evalFn_garble p ι κ F hF f hf ρ x hx]
    at hY
  rw [hd, PMF.support_pure, Set.mem_singleton_iff, hY] at hy
  rw [hy]
  unfold decodeFn
  rw [decodeArgs_encodeTuple' _ (by simp [hf.2.2.1])]
  simp only [garbleFn]
  rw [decodeArgs_encodeTuple' _ (by simp [hf.2.2.1]), Option.getD_some,
    decAll_honest _ (tokOf_ne _ _) (val f x)]
  rfl

/-- **Output simulatability** (Definition 23.4), with `Reverse = reverseFn`. -/
theorem LawsC.outputSimulatable (hl : LawsC p ι κ F impl) (hF : FLen ι κ F) : OutputSimulatable p impl := by
  intro f hf g hg x hx Y hY Y' hY'
  rw [hl.garble f hf] at hg
  have he := hl.evalLaw hf hg hx
  have hr := hl.reverse f hf g hg (f.eval x) (by simpa [Circuit.eval] using hf.2.2.1)
  rw [garbleLaw, PMF.support_map] at hg
  obtain ⟨ρ, -, rfl⟩ := hg
  rw [he, PMF.support_pure, Set.mem_singleton_iff, evalFn_garble p ι κ F hF f hf ρ x hx]
    at hY
  rw [hr, PMF.support_pure, Set.mem_singleton_iff] at hY'
  rw [hY, hY']
  unfold reverseFn
  simp only [garbleFn]
  rw [decodeArgs_encodeTuple' _ (by simp [hf.2.2.1]), Option.getD_some,
    zipWith_pick_map _ _ _ (by simp [Circuit.eval])]
  congr 1
  unfold Circuit.eval
  rw [List.zipWith_map_right]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [val]

theorem LawsC.oblOracle_eq {p : Params} {ι κ : ℕ} {F : List Bool → List Bool → List Bool}
    {impl : Impl sig} (hl : LawsC p ι κ F impl) (b : Bool) :
    oblOracle p impl b = oneShot p (realAns p ι κ F) b := by
  funext q s
  cases s
  · unfold oblOracle oneShot
    simp only [Bool.false_eq_true, ite_false]
    rcases hq : decodeArgs 3 q.2 with _ | ⟨_ | ⟨wf, _ | ⟨x₀, _ | ⟨x₁, _ | ⟨y, rest⟩⟩⟩⟩⟩
    all_goals simp only [hq]
    rcases hf : decodeBy encCircuit wf with _ | f
    · rfl
    · dsimp only
      by_cases hv : IsCircuit p f ∧ IsInput p x₀ ∧ IsInput p x₁
      · rw [if_pos hv, if_pos hv, hl.garble f hv.1, realAns, PMF.map_comp, ← PMF.bind_pure_comp]
        apply Probability.PMF.bind_congr_on_support
        intro g hg
        rw [hl.encode f hv.1 g hg (if b then x₁ else x₀) (by cases b <;> simp [hv.2.1, hv.2.2]), PMF.pure_map]
        rfl
      · rw [if_neg hv, if_neg hv]
  · simp [oblOracle, oneShot]

theorem LawsC.authOracle_eq {p : Params} {ι κ : ℕ} {F : List Bool → List Bool → List Bool}
    {impl : Impl sig} (hl : LawsC p ι κ F impl) :
    authOracle p impl = oneShotS p (realAuthAns p ι κ F) := by
  funext q s
  cases s with
  | some g => rfl
  | none =>
    unfold authOracle oneShotS authQuery
    rcases hq : decodeArgs 2 q.2 with _ | ⟨_ | ⟨wf, _ | ⟨x, _ | ⟨y, rest⟩⟩⟩⟩
    all_goals simp only [hq]
    rcases hf : decodeBy encCircuit wf with _ | f
    · rfl
    · dsimp only
      by_cases hv : IsCircuit p f ∧ IsInput p x
      · rw [if_pos hv, if_pos hv]
        dsimp only
        rw [hl.garble f hv.1, realAuthAns, PMF.map_comp, ← PMF.bind_pure_comp]
        apply Probability.PMF.bind_congr_on_support
        intro g hg
        rw [hl.encode f hv.1 g hg x hv.2, PMF.pure_map]
        rfl
      · rw [if_neg hv, if_neg hv]

theorem LawsC.authWin_le {p : Params} {ι κ : ℕ} {F : List Bool → List Bool → List Bool}
    {impl : Impl sig} (hl : LawsC p ι κ F impl) (hF : FLen ι κ F) (A : Machine 1) :
    (authExp p impl A).toOuterMeasure {o | AuthWins o} ≤
      (runS p A (ansH p ι κ F 0)).toOuterMeasure {r | ForgeE p r} := by
  let ψ0 : Circuit × List Bool × HR p ι κ → Garbled := fun s =>
    ((garbleFn p ι F s.1 s.2.2.1).1, encodeFn p (garbleFn p ι F s.1 s.2.2.1).2.1 s.2.1,
      (garbleFn p ι F s.1 s.2.2.1).2.2)
  have e1 : runS p A (realAuthAns p ι κ F) =
      (runS p A (ansH p ι κ F 0)).map (fun r => (r.1, r.2.map ψ0)) := by
    refine (runS_mapState p A _ _ ψ0 (fun f x hf hx => ?_)).symm
    unfold ansH realAuthAns garbleLaw
    rw [PMF.map_comp, PMF.map_comp]
    have : ((fun c : List Bool × (Circuit × List Bool × HR p ι κ) => (c.1, ψ0 c.2)) ∘
        fun σ : HR p ι κ => (hybView p ι κ F f (val f x) 0 σ, (f, x, σ))) =
        fun σ => ((fun g : Garbled => (encodeTuple [g.1, encodeFn p g.2.1 x],
          (g.1, encodeFn p g.2.1 x, g.2.2))) ∘ garbleFn p ι F f) σ.1 := by
      funext σ
      simp only [Function.comp_apply, ψ0]
      rw [hybView_zero p ι κ F f x hx σ]
    rw [this, unif_prod_map_fst]
  let Φ : List Bool × Option Garbled → AuthOutcome := fun r =>
    match r.2 with
    | some (F', X, d) => (true, r.1, evalFn p ι κ F F' X, decodeFn p d r.1)
    | none => (false, r.1, [], [])
  have e2 : authExp p impl A = (runS p A (realAuthAns p ι κ F)).map Φ := by
    unfold authExp
    rw [hl.authOracle_eq, ← PMF.bind_pure_comp]
    change (runS p A (realAuthAns p ι κ F)).bind _ = _
    apply Probability.PMF.bind_congr_on_support
    intro r hr
    have hinv := runS_inv p A (realAuthAns p ι κ F)
      (fun f x s => IsCircuit p f ∧ IsInput p x ∧ ∃ g ∈ (garbleLaw p ι κ F f).support,
        s = (g.1, encodeFn p g.2.1 x, g.2.2))
      (fun f x hf hx c hc => by
        rw [realAuthAns, PMF.mem_support_map_iff] at hc
        obtain ⟨g,hg,rfl⟩ := hc
        exact ⟨hf,hx,g,hg,rfl⟩) r hr
    rcases r with ⟨Y, _ | s⟩
    · rfl
    · obtain ⟨f,x,hf,hx,g,hg,rfl⟩ := hinv s (by simp)
      simp only [hl.eval f hf g hg x hx, hl.decode f hf g hg Y, PMF.pure_bind,
        PMF.pure_map, Function.comp_apply, Φ]
  rw [e2, e1, PMF.map_comp, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_mono
  rintro ⟨Y, st⟩ ⟨hw, hr⟩
  have hinv := runS_inv p A (ansH p ι κ F 0)
    (fun f x s => s.1 = f ∧ s.2.1 = x ∧ IsCircuit p f ∧ IsInput p x)
    (fun f x hf hx c hc => by
      unfold ansH at hc
      rw [PMF.support_map] at hc
      obtain ⟨σ, -, rfl⟩ := hc
      exact ⟨rfl, rfl, hf, hx⟩) _ hr
  rcases st with _ | ⟨f, x, σ⟩
  · simp [Φ, AuthWins] at hw
  · obtain ⟨f', x', rfl, rfl, hf, hx⟩ := hinv _ rfl
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Function.comp_apply, Option.map_some, Φ,
      AuthWins, ψ0] at hw
    exact ⟨f, x, σ, rfl, forge_of_win hF hf σ.1 hx Y hw.2.2 hw.2.1⟩

end Foundations.Yao
