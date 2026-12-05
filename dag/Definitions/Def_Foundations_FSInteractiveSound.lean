import Definitions.Def_Foundations_FiatShamirROMSound
import Definitions.Def_Foundations_SigmaSoundness

/-! # Fiat–Shamir from statistical interactive soundness in the ROM
For each framed hash coordinate, maximize the unbounded interactive prover's chance of
success by choosing an accepting response on every challenge that admits one. An upper
bound on all interactive strategies therefore bounds the bad mass of every fresh hash.
The clocked machine can perform at most its clock plus one verifier lookup. -/
namespace Foundations.FSInteractiveSound
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMSound SigmaSoundness
open scoped ENNReal

variable (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)

noncomputable def strategy (y : R.Y) (t : Word) : Strategy R := by
  classical
  exact ⟨y,t,fun c => if e : ∃ z, Accepting p I y t c z then e.choose else []⟩

theorem coordinate_bound (ε : ℝ≥0∞)
    (sound : ∀ a : Strategy R, (SigmaSoundness.game p I (PMF.pure a)).toOuterMeasure {true} ≤ ε)
    (u : Word) : (uniformWord p.chalLen).toOuterMeasure {c | target R p I u c} ≤ ε := by
  classical
  by_cases exists_c : ∃ c, target R p I u c
  · obtain ⟨_,y,t,_,rfl,_,_,_⟩ := exists_c
    specialize sound (strategy R p I y t)
    rw [SigmaSoundness.game,PMF.pure_bind,PMF.toOuterMeasure_map_apply] at sound
    apply le_trans ((uniformWord p.chalLen).toOuterMeasure.mono _) sound
    intro c hc
    obtain ⟨v,t',z,eq,hv,_,hz⟩ := hc
    have eqs := encodeTuple_injective eq
    simp only [List.cons.injEq,and_true] at eqs
    obtain ⟨rfl,rfl⟩ := And.intro (R.encY.injective eqs.1) eqs.2
    have ex : ∃ w, Accepting p I y t c w := ⟨z,hz⟩
    simpa [SigmaSoundness.wins,strategy,hv,ex] using ex.choose_spec
  · have h0 : {c | target R p I u c} = ∅ := by
      ext c
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      exact fun hc => exists_c ⟨c,hc⟩
    simp [h0]

/-- Time-plus-one loss in ROM soundness from Attack Game 20.1 against arbitrary strategies. -/
theorem reduction (h : ROM.Params) (len : h.outLen=p.chalLen) (ε : ℝ≥0∞)
    (sound : ∀ a : Strategy R, (SigmaSoundness.game p I (PMF.pure a)).toOuterMeasure {true} ≤ ε)
    (A : Machine 1) (input : Word) :
    (execution h A input).toOuterMeasure {r | forgery h R p I r.1} ≤ (A.time+1 : ℕ)*ε := by
  rw [← (execution h A input).toOuterMeasure_apply_inter_support {r | forgery h R p I r.1}]
  have incl : {r | forgery h R p I r.1} ∩ (execution h A input).support ⊆ {r | marked (target R p I) r.2} :=
    fun r hr => win_marks h R p I A input r hr.2 hr.1
  apply le_trans ((execution h A input).toOuterMeasure.mono incl)
  exact table_bound h _ ε (fun u => len ▸ coordinate_bound R p I ε sound u) _ _ (client_bounded A input)

end Foundations.FSInteractiveSound
