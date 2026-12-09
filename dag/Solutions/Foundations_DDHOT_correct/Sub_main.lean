import Definitions.Def_Foundations_Impl_DDHOT

open SigabaNeo Foundations Foundations.DDHOT

theorem solution (P : DLog.ZpParams) (hP : P.Valid) (secBits t : ℕ) (I : Impl OT.sig)
    (h : Laws P secBits t I) : OT.Correct (params secBits t) I := by
  haveI : Fact P.q.Prime := ⟨hP.2.1⟩
  intro m n σ s r hm hn hs hr tr htr
  change m.length = 1 at hm
  change n.length = 1 at hn
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hm
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hn
  unfold OT.run at htr
  simp only [h.s1 i j s hs, PMF.pure_bind, h.r1 σ r _ hr, h.s2 i j s _ hs,
    h.r2 σ r _ _ _ _ hr, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at htr
  subst tr
  cases σ <;> cases i <;> cases j <;> simp [pair, mask]
