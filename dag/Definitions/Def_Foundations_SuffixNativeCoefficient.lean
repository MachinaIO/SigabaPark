import Definitions.Def_Foundations_SuffixCellAdvantage

namespace Foundations.SuffixNativeCoefficient
open SigabaNeo Cslib Cascade NMAC SuffixQueryCoefficient SuffixCellAdvantage
open PublicPacketCost HashExtensionBlock CommonSuffixBound HashExtensionPair CommonSuffixMachine
attribute [local irreducible] SuffixPlantedSlot.machine FixedScheduleMachine.scan
theorem collision (s k n bits Q L : ℕ) (f G : Impl PRF.sig) (F : List Bool → List Bool → List Bool)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (impl : IsCascade (prfP s k n) (L+1) bits F G)
    (wf : PrefixFreePRF.WellFormed (cp (prfP s k n) (L+1) bits) G)
    (m : Fin Q ↪ Msg) (hm : ∀ i, admissible (cp (prfP s k n) (L+1) bits) (m i))
    (hl : ∀ i,(m i).length≤L) (space : L*Q<2^n) (d : ℝ) (hd : 0≤d) :
    let p := prfP s k n
    let c := cp p (L+1) bits
    let ms := List.ofFn (queries c m)
    let x : Args := ⟨s,bits,k,n,L+1,0,f,probe c ms⟩
    (∀ j<L+1,∀ i<min Q x.A.time,advantage p f (tester x j i)≤d) →
      original c G m ≤ ((L+1:ℕ):ℝ)*Q*d + (Q.choose 2:ℝ)/2^k := by
  intro p c ms x bound
  let xs := ms.map encodeTuple
  have len : xs.length=Q := by simp [xs,ms]
  have h := schedule p (L+1) bits F xs c.outLen (MultiReplyCollision.machine c.outLen ms.length) d hd
  have gap := h (by
    intro j hj i hi
    change i<min xs.length x.A.time at hi
    rw [len] at hi
    have hi' := hi
    exact (adjacent x F hc hw j i hj (hi'.le.trans ((min_le_right Q x.A.time).trans
      (GGM.log_bounds x.A.time x.A.cost x.A.one_le_cost (Nat.le_add_right ..)).1))).le.trans (bound _ hj _ hi'))
  rw [len] at gap
  have tr := transfer c G wf (IteratedHashSuffix.extension_law _ _ _ _ _ impl) m hm hl space
  apply tr.trans
  apply add_le_add_left
  change |outputsOne (PrefixFreePRF.pfExp c (PrefixFreePRF.realFun c G) x.A)-outputsOne (PrefixFreePRF.pfExp c (PrefixFreePRF.idealFun c) x.A)|≤_
  rw [GGM.outputsOne_eq,GGM.outputsOne_eq,real_eq_hyb0 p (L+1) bits F x.A G impl,
    show (PrefixFreePRF.pfExp c (PrefixFreePRF.idealFun c) (probe c ms)).map Prod.fst=hyb p (L+1) bits F x.A (L+1)
      from ideal_eq_hyb p (L+1) bits F x.A]
  exact gap
abbrev Candidate (M : Type) (Q L : ℕ) := CommonSuffixMixture.Batch M Q × Fin (L+1) × Fin (Q+1)
noncomputable def config {M : Type} (s k n bits L Q : ℕ) (f : Impl PRF.sig) (msg : M ↪ Msg)
    (z : CommonSuffixMixture.Batch M Q) : Args :=
  let c := cp (prfP s k n) (L+1) bits
  ⟨s,bits,k,n,L+1,0,f,probe c (List.ofFn (queries c (z.2.trans msg)))⟩
noncomputable def selected {M : Type} (s k n bits L Q : ℕ) (f : Impl PRF.sig) (msg : M ↪ Msg)
    (z : Candidate M Q L) := tester (config s k n bits L Q f msg z.1) z.2.1.val z.2.2.val
noncomputable def budget {M : Type} (s k n bits L Q : ℕ) (f : Impl PRF.sig) (msg : M ↪ Msg)
    (z : Candidate M Q L) :=
  let x := config s k n bits L Q f msg z.1
  SuffixFixedForward.budget (ResumeCost.args x) (ContextTape.persistent (T x) (SuffixPlantedSlot.initial z.2.1.val z.2.2.val))
theorem selected_cost {M : Type} (s k n bits L Q : ℕ) (f : Impl PRF.sig) (msg : M ↪ Msg)
    (z : Candidate M Q L) : (selected s k n bits L Q f msg z).cost≤budget s k n bits L Q f msg z := by
  unfold selected tester SuffixPlantedSlot.machine budget
  let x := config s k n bits L Q f msg z.1
  exact SuffixFixedForward.cost (ResumeCost.args x) (ContextTape.persistent (T x) (SuffixPlantedSlot.initial z.2.1.val z.2.2.val))
attribute [local irreducible] budget
theorem mixture {M : Type} [Fintype M] [DecidableEq M] (s k n bits L Q : ℕ) (f G : Impl PRF.sig)
    (F : List Bool → List Bool → List Bool) (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f)
    (impl : IsCascade (prfP s k n) (L+1) bits F G)
    (wf : PrefixFreePRF.WellFormed (cp (prfP s k n) (L+1) bits) G) (msg : M ↪ Msg)
    (hm : ∀ i, admissible (cp (prfP s k n) (L+1) bits) (msg i)) (hl : ∀ i,(msg i).length≤L)
    (space : L*Q<2^n) (D : PMF (CommonSuffixMixture.Batch M Q)) :
    let p := prfP s k n
    let c := cp p (L+1) bits
    ∃ z : Candidate M Q L, let B := selected s k n bits L Q f msg z
      B.cost≤budget s k n bits L Q f msg z ∧
      prob (D.bind fun b => (uniformWord k).map fun key => decide
        (¬Function.Injective (value c G key ∘ (b.2.trans msg)))) (·=true) ≤
        ((L+1:ℕ):ℝ)*Q*advantage p f B+(Q.choose 2:ℝ)/2^k := by
  classical
  intro p c
  let B := selected s k n bits L Q f msg
  let empty : CommonSuffixMixture.Batch M Q := ⟨⟨0,by omega⟩,⟨Fin.elim0,fun i => Fin.elim0 i⟩⟩
  have ne : (Finset.univ : Finset (Candidate M Q L)).Nonempty := ⟨(empty,0,0),Finset.mem_univ _⟩
  obtain ⟨z,_,best⟩ := Finset.univ.exists_max_image (fun z => advantage p f (B z)) ne
  refine ⟨z,selected_cost s k n bits L Q f msg z,?_⟩
  have hd : 0≤advantage p f (B z) := abs_nonneg _
  apply HashPrediction.mix_le _ _ _ (by positivity)
  intro b
  have cap : b.1.val≤Q := Nat.le_of_lt_succ b.1.isLt
  have per := collision s k n bits b.1.val L f G F hc hw impl wf (b.2.trans msg)
    (fun i => hm (b.2 i)) (fun i => hl (b.2 i)) ((Nat.mul_le_mul_left L cap).trans_lt space)
    (advantage p f (B z)) hd (by
      intro j hj i hi
      let z' : Candidate M Q L := (b,⟨j,hj⟩,⟨i,by have := hi.trans_le (min_le_left ..);omega⟩)
      have h := best z' (Finset.mem_univ z')
      exact h)
  unfold original prob at per
  unfold prob
  rw [PMF.toOuterMeasure_map_apply]
  simp only [Set.preimage,Set.mem_setOf_eq,decide_eq_true_eq]
  apply per.trans
  gcongr
end Foundations.SuffixNativeCoefficient
