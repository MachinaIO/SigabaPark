import Definitions.Def_Foundations_ECBCMixedPackage

/-! Fresh-tag guessing for arbitrary word machines on a bounded variable-length domain. -/
namespace Foundations.ECBCMixedGuess
open SigabaNeo Cslib Crypto Turing PrefixCBCExpansion HashComposeMachineView PRFMAC
open ECBCMixedPackage (raw)
open scoped ENNReal
def touched {T : ℕ} (d : Relay.WordLe T) (s : List (W × W)) := ∃ e ∈ s,e.1=d.val
noncomputable def guess (T w : ℕ) (v : W) : Option (Relay.WordLe T × Block w) :=
  match decodeArgs 2 v with
  | some [x,t] => if h : x.length≤T then some (⟨x,h⟩,PRF.wordFun w t) else none
  | _ => none

theorem ideal (T w : ℕ) (p : MAC.Params) (valid : ∀ x, MAC.IsMsg p x ↔ x.length≤T) (A : Machine 1) :
    let U := Probability.PMF.uniformOfFintype (Relay.WordLe T → Block w)
    (U.bind fun f => gameWith p (fun x => PMF.pure (raw f x)) A) true ≤ ((2:ℝ≥0∞)^w)⁻¹ := by
  classical
  let O := fun f : Relay.WordLe T → Block w => gameOracle p (fun x => PMF.pure (raw f x))
  let Inv := fun (f : Relay.WordLe T → Block w) (s : List (W × W)) => ∀ e ∈ s,e.2=raw f e.1
  have inv (f : Relay.WordLe T → Block w) : ∀ r ∈ (A.runWith (O f) (MAC.paramsWord p) []).support,Inv f r.2 := by
    apply runWith_support_inv _ (Inv f) _ _ [] (by simp [Inv])
    intro q s hs y hy
    unfold O gameOracle at hy
    split_ifs at hy <;> simp only [PMF.pure_map,PMF.mem_support_pure_iff] at hy <;> subst y
    · intro e he
      rcases List.mem_append.mp he with he|he
      · exact hs e he
      · simp only [List.mem_singleton] at he
        subst e;rfl
    · exact hs
  have check (f : Relay.WordLe T → Block w) (s : List (W × W)) (hs : Inv f s) (v : W) :
      winsWith p (accLaw (fun x => PMF.pure (raw f x))) s v true ≤
        ind (∃ d,guess T w v=some (d,f d) ∧ ¬touched d s) := by
    unfold winsWith guess
    rcases h : decodeArgs 2 v with _ | ⟨_ | ⟨x, _ | ⟨t, _ | ⟨_, _⟩⟩⟩⟩
    all_goals try (simp only [PMF.pure_apply,Bool.true_eq_false,ite_false];exact zero_le)
    simp only
    by_cases ok : MAC.IsMsg p x ∧ (x,t) ∉ s
    · rw [if_pos ok]
      have hx := (valid x).mp ok.1
      by_cases hit : raw f x=t
      · have hguess : PRF.wordFun w t=f ⟨x,hx⟩ := by rw [←hit,raw,dif_pos hx,PRF.wordFun_funWord]
        have fresh : ¬touched (⟨x,hx⟩ : Relay.WordLe T) s := by
          rintro ⟨e,he,eq⟩
          have et := hs e he
          have ep : e=(x,t) := Prod.ext eq (et.trans (eq ▸ hit))
          exact ok.2 (ep ▸ he)
        rw [ind_pos ⟨⟨x,hx⟩,by simp [hx,hguess],fresh⟩]
        exact PMF.coe_le_one _ _
      · simp [accLaw,hit]
    · simp [ok]
  rw [show (2:ℝ≥0∞)^w=(Fintype.card (Block w):ℝ≥0∞) by simp [BitString.card]]
  refine le_trans ?_ (fresh_guess O touched ?_ ?_ (A.machine.runOracle A.time (MAC.paramsWord p)) [] (guess T w))
  · rw [PMF.bind_apply,tsum_fintype]
    apply Finset.sum_le_sum
    intro f _
    rw [Probability.PMF.uniformOfFintype_apply]
    gcongr
    unfold gameWith forgeWith
    rw [PMF.bind_apply]
    apply tsum_le_tsum
    intro r
    by_cases hr : r ∈ (A.runWith (O f) (MAC.paramsWord p) []).support
    · exact mul_le_mul_right (check f r.2 (inv f r hr) r.1) _
    · have z := (PMF.apply_eq_zero_iff _ _).mpr hr
      change _ * _ ≤ (A.runWith (O f) (MAC.paramsWord p) [] r) * _
      change (A.runWith (O f) (MAC.paramsWord p) [] r) * _ ≤ _
      rw [z,zero_mul];exact zero_le
  · rintro f q s d ⟨e,he,eq⟩ y hy
    unfold O gameOracle at hy
    split_ifs at hy <;> simp only [PMF.pure_map,PMF.mem_support_pure_iff] at hy <;> subst y
    · exact ⟨e,List.mem_append_left _ he,eq⟩
    · exact ⟨e,he,eq⟩
  · intro f q s d z hs y hy
    unfold O gameOracle
    split_ifs with hq
    · have hx := (valid _).mp hq
      simp only [raw,dif_pos hx,PMF.pure_map,PMF.pure_apply]
      by_cases eq : (⟨q.2,hx⟩ : Relay.WordLe T)=d
      · have miss (a : W) : y≠(a,s++[(q.2,a)]) := by
          rintro rfl
          exact hy ⟨_,List.mem_append_right _ (List.mem_singleton_self _),congrArg Subtype.val eq⟩
        simp [miss]
      · rw [Function.update_of_ne eq]
    · rfl
end Foundations.ECBCMixedGuess
