import Definitions.Def_Foundations_NMAC_CompareCost

/-! # The NMAC prefix-free collision finder with uniform polynomial cost -/
namespace Foundations.NMAC
open SigabaNeo Cslib Foundations.HashSignU

theorem collision_finder_uniform : ∃ c e : ℕ, ∀ (s k n m s' : ℕ) (A : Machine 1),
    1 ≤ n → ∃ B : Machine 1, Red2LawB s k n m s' (Nat.log 2 A.time+1) A B ∧
      B.cost ≤ c*((s+s'+k+n+m+1)*A.cost)^e := by
  obtain ⟨C,D,hp⟩ := PairMachine.preparation
  obtain ⟨K,E,hd⟩ := ComparePhase.cost_uniform
  apply Exists.intro; apply Exists.intro
  intro s k n m s' A hn
  let X := (s+s'+k+n+m+1)*A.cost
  have hpX : s+s'+k+n+m+1 ≤ X := Nat.le_mul_of_pos_right _ A.one_le_cost
  have hX : 1 ≤ X := by omega
  have hk : k ≤ X := by omega
  have hA : A.cost ≤ X := Nat.le_mul_of_pos_left _ (by omega)
  have hZ : X ≤ 8*X := by omega
  have hw : (PrefixFreePRF.paramsWord (pN s k n m s')).length ≤ 8*X := by
    simp [pN,nmacParams,pFn,prfP,PrefixFreePRF.paramsWord,Glue.length_encodeTuple,unary]
    omega
  obtain ⟨M,hM,hcost⟩ := hp s k n m s' A (8*X) (by omega) hw (by omega)
    (by omega) (by omega) (by omega)
  refine ⟨ComparePhase.machine M k,?_,?_⟩
  · apply PairMachine.red2_of_compare s k n m s' hn A _ M (hM [])
    intro g hg
    apply ComparePhase.run_machine M k _ _ g hg
    intro w hw
    have hl : w.length ≤ M.time := by
      apply MRoutine.length_le_of_sampleRun M (Op := Fin 1) (σ := Unit) (fun _ u => PMF.pure ([],u)) () [] w () 
      rw [TidyRun.runWith_sampleRun]
      exact (PMF.mem_support_map_iff ..).mpr ⟨w,hw,rfl⟩
    rw [hM []] at hw
    rcases ComparePhase.prep_good s k n m s' A w hw with h | ⟨q,r,he,hq,hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨q,r,he,hq.trans hl,hr.trans hl⟩
  · have hM' := hcost.trans (pb_mul (pc (Z := X) C) (pb_pow D (pb_mul (pc 8) (pv (Z := X)))))
    have hk' := hk.trans (pv (Z := X))
    apply (hd M k (M.cost+k+1) (by omega) (by omega) (by omega)).trans
    exact pb_mul (pc K) (pb_pow E (pb_add hX (pb_add hX hM' hk') (pc 1)))

end Foundations.NMAC
