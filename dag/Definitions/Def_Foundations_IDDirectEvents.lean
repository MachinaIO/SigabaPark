import Definitions.Def_Foundations_IDDirectSimulation

/-! # Winning continuations in the actual direct game
The stopped query fixes one commitment. Every winning continuation records
a response satisfying the supplied verifier law for that same commitment. -/
namespace Foundations.IDDirectBridge
open SigabaNeo Cslib Turing MultiTapeMachine SchnorrID RewindKit CoinLog StopSim
open scoped ENNReal
variable (keep : W → W) (good : W → W → W → Prop)
variable {p : ID.Params} {impl : Impl ID.sig} {ℓ : ℕ} {vk : W} (sk : W)
def Invariant (u cw : List Bool) (sr : RState) : Prop :=
  sr.1.impersonating = true ∧ sr.1.attempts ≠ 0 ∧
    (∀ j e, sr.1.verifiers.getD j none = some e → e = (vstOf (keep u) cw, true)) ∧
    (sr.1.won = true → ∃ z, sr.2 = some z ∧ good u cw z)

theorem invariant_step
    (hl : Laws p impl ℓ vk keep good) (u cw : List Bool) (hcw : cw.length = ℓ) (q : Q3)
    (sr : RState) (h : Invariant keep good u cw sr) :
    ∀ x ∈ (orec p impl vk sk q sr).support, Invariant keep good u cw x.2 := by
  obtain ⟨i, w⟩ := q
  obtain ⟨s, r⟩ := sr
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro x hx
  rw [orec, PMF.support_map] at hx
  obtain ⟨as, has, rfl⟩ := hx
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [odir_zero, PMF.mem_support_pure_iff] at has
    subst has
    refine ⟨rfl, h2, h3, ?_⟩
    have h02 : ¬ ((0 : Fin 3) = 2) := by decide
    simpa [h02] using h4
  · have hm : ID.mayOpenVerifier ID.Attack.direct s = false := by
      simp only at h1 h2
      simp [ID.mayOpenVerifier, h1, ID.Attack.direct, h2]
    rw [odir_one, hm, if_neg (by simp), PMF.mem_support_pure_iff] at has
    subst has
    have h12 : ¬ ((1 : Fin 3) = 2) := by decide
    exact ⟨h1, h2, h3, by simpa [h12] using h4⟩
  · rw [odir_two] at has
    have hkeep : as = ([], s) → Invariant keep good u cw
        (as.1, (as.2, if (2 : Fin 3) = 2 ∧ as.2.won = true ∧ s.won = false then some (zOf w)
          else r)).2 := by
      rintro rfl
      refine ⟨h1, h2, h3, fun hw => ?_⟩
      simp only at hw
      simp only [hw, Bool.true_eq_false, and_false, if_false]
      exact h4 hw
    split at has
    · rename_i jw z hd
      split at has
      · rename_i j _
        split at has
        · rename_i vst isAtt he
          obtain ⟨rfl, rfl⟩ : vst = vstOf (keep u) cw ∧ isAtt = true := by
            have := h3 j _ he; simp only [Prod.mk.injEq] at this; exact this
          rw [PMF.support_map] at has
          obtain ⟨b, hb, rfl⟩ := has
          refine ⟨h1, h2, fun j' e he' => h3 j' e (getD_set_none _ _ _ _ he'), fun hw => ?_⟩
          simp only at hw ⊢
          by_cases hs : s.won = true
          · have hs' : ¬ (s.won = false) := by simp [hs]
            simp only [hs', and_false, if_false]
            exact h4 hs
          · have hs' : s.won = false := by simpa using hs
            rw [hs', Bool.false_or] at hw
            simp only [Bool.true_and, beq_iff_eq] at hw
            have hacc := (hl.verify2 u cw z hcw b hb).mp hw
            have hz : zOf w = z := by rw [zOf, hd]
            refine ⟨z, ?_, hacc⟩
            simp [hs', hw, hz]
        · exact hkeep (by rw [PMF.mem_support_pure_iff] at has; exact has)
      · exact hkeep (by rw [PMF.mem_support_pure_iff] at has; exact has)
    · exact hkeep (by rw [PMF.mem_support_pure_iff] at has; exact has)

/-- The state right after the attempt satisfies `InvPost`. -/
theorem invariant_start {ℓ : ℕ} (q : Q3) (sr : RState) (h : Inv0 sr)
    (hs : stopQ q sr = true) (c : Chal ℓ) :
    Invariant keep good q.2 (List.ofFn c) (update keep q sr c) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [stopQ, Bool.and_eq_true, decide_eq_true_eq] at hs
  refine ⟨hs.2, by simp [update], fun j e he => ?_, fun hw => ?_⟩
  · simp only [update, h1, List.nil_append] at he
    rcases j with _ | j
    · simpa using he.symm
    · simp at he
  · simp [update, h2] at hw

/-- **Every winning continuation records an accepting response** for the stopping commitment
`u_t = q.2` and the challenge `c`. -/
theorem accepted
    (hl : Laws p impl ℓ vk keep good) (prog : Split.Prog Q3 (List Bool) (List Bool)) (q : Q3)
    (sr : RState) (k : List Bool → Split.Prog Q3 (List Bool) (List Bool))
    (hx : Sum.inr (q, sr, k) ∈
      (Split.splitRun (orec p impl vk sk) stopQ prog ({}, none)).support)
    (c : Chal ℓ) (x : List Bool × RState)
    (hxs : x ∈ (Split.answer (orec p impl vk sk) ansF (update keep)
      (Sum.inr (q, sr, k)) c).support) (hw : winW x = true) :
    ∃ z, x.2.2 = some z ∧ good q.2 (List.ofFn c) z := by
  obtain ⟨h0, hs⟩ := inv_of_inr p impl _ _ prog q sr k hx
  have hpost := Split.support_runWith_inv (orec p impl vk sk)
    (Invariant keep good q.2 (List.ofFn c)) (invariant_step keep good sk hl q.2 (List.ofFn c) (by simp))
    (k (ansF q sr c)) (update keep q sr c) (invariant_start keep good q sr h0 hs c) x hxs
  exact hpost.2.2.2 hw

abbrev Outcome := Split.Outcome Q3 W (RState × Option W) W
def commitment : Outcome → W
  | .inl _ => []
  | .inr (q,_,_) => q.2
theorem good_resume (hl : Laws p impl ℓ vk keep good)
    (A : Machine 3) 
    (o : Split.Outcome Q3 (List Bool) (RState × Option (List Bool)) (List Bool))
    (ho : o ∈ (Split.splitRun (recO (orec p impl vk sk) stopQ) (stopR stopQ)
      (progOf p A vk) (({}, none), none)).support)
    (x : PassEnd) (hx : x ∈ (Split.resume (recO (orec p impl vk sk) stopQ) o).support)
    (v : List Bool × List Bool) (hv : wd x = some v) : good (commitment o) v.1 v.2 := by
  rw [splitRun_recO, PMF.support_map] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  rcases o' with ⟨a, s⟩ | ⟨q, s, k⟩
  · simp only [liftO, Split.resume, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    simp [wd] at hv
  · obtain ⟨h0, hst⟩ := inv_of_inr p impl _ _ _ q s k ho'
    simp only [liftO] at hx
    rw [resume_recO_inr (orec p impl vk sk) stopQ q s k hst,
      IDDirectBridge.stop keep good hl sk q s h0 hst, PMF.bind_map] at hx
    simp only [PMF.mem_support_bind_iff, Function.comp_apply, PMF.support_map,
      Set.mem_image] at hx
    obtain ⟨c, -, x0, hx0, rfl⟩ := hx
    simp only [wd] at hv
    cases hw : x0.2.1.won
    · simp [hw] at hv
    · simp only [hw, ite_true, Option.some.injEq] at hv
      subst hv
      obtain ⟨z,hz,ok⟩ := accepted keep good sk hl _ q s k ho' c x0 hx0 hw
      simpa only [chOf_ansF,hz,Option.getD_some,commitment,liftO] using ok
end Foundations.IDDirectBridge
