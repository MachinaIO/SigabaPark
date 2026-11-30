import Definitions.Def_Foundations_Impl_GGM_RoutineMach
import Definitions.Def_Foundations_Yao_HostBatch

/-! A host batch leaves the private flag followed by the framed prefix table.
The closed machine receives that state and the original query as two fields. -/

namespace Foundations.Yao.HandlerLocal
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR ElGamalM GGMRoutine

noncomputable def program (M : Machine) (L E : ℕ) (q es : List Bool) :
    ProbComp (Store (nT M)) :=
  (fun w => G M q (Prog.run (stC (NN L E M))
    (Function.update (vA (q.take (L+1)) es) 41 w))) <$>
    M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time
      (encodeTuple [q.take (L+1),es])

theorem closed (M : Machine) (L E : ℕ) (q es : List Bool) (hE : es.length ≤ E) :
    SRuns (phases L E M) (tT L E M)
      (fun s => s = Inline.layout q [] es)
      (fun _ => ProbOracleComp.sample (program M L E q es)) := by
  set N := NN L E M
  set C := q.take (L + 1) with hCdef
  have hC : C.length ≤ L + 1 := List.length_take_le _ _
  set x := encodeTuple [C, es]
  set s0 := G M q (lv [] es)
  set s1 := G M q (Function.update (lv [] es) 39 C)
  set s2 := G M q (vA C es)
  set s3 := fun w => G M q (Function.update (vA C es) 41 w)
  -- phase 1
  have h1 : SRuns (takePhase (Op := Empty) L (eT M)) (takeTime L) (fun s => s = s0)
      (fun _ => pure s1) := by
    refine sruns_congr ((srunsTake (Op := Empty) L (eT M)).mono le_rfl (fun s hs => ?_))
      (fun s hs σ O u => ?_)
    · subst hs; rw [eT_out, eT_two]; simp [s0, lv]
    · subst hs
      simp only [s0, s1]
      rw [eT_out, eT_in, G_zero, update_G]
  -- phase 2
  have h2 : SRuns (viewPhase M (stA N)) (Prog.timeBoundT (stA N) (ℓB L E M)) (fun s => s = s1)
      (fun _ => pure s2) := by
    refine sruns_congr ((srunsViewCF M (stA N) (wf_of_lf _ (lf_stA N)) (cf_stA N)
      (ℓB L E M)).mono le_rfl (fun s hs => ?_)) (fun s hs σ O u => ?_)
    · subst hs; simp only [s1]; rw [G_comp]; exact fits_s1 L E M C es hC hE
    · subst hs
      simp only [s1, s2]
      rw [G_comp, embedF_G, run_stA N C es (by unfold N NN; omega) (by unfold N NN; omega)]
  -- phase 3
  have h3 : SRuns (machPhase M (eB M)) (machTime M) (fun s => s = s2)
      (fun _ => ProbOracleComp.sample (s3 <$>
        M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time x)) := by
    refine sruns_congr ((srunsMach M (eB M)).mono le_rfl (fun s hs => ?_))
      (fun s hs σ O u => ?_)
    · subst hs
      intro j hj
      by_cases ho : j = outW M
      · subst ho; simp only [s2]; rw [eB_outW, G_eW]; simp [vA, lv]
      · exact G_big _ _ _ (by rw [eB_other M j hj ho]; omega)
    · subst hs
      simp only [s2]
      rw [eB_inW, eB_outW, G_eW]
      simp only [s3, update_G, vA, Function.update_self]
      rfl
  -- phase 4
  have h4 := (srunsViewCF M (stC N) (wf_of_lf _ (lf_stC N)) (cf_stC N) (ℓB L E M)).mono le_rfl
    (P' := fun s => ∃ w ∈ (M.run x).support, s = s3 w) (fun s ⟨w, hw, hs⟩ => by
      subst hs
      simp only [s3]
      rw [G_comp]
      exact fits_s3 L E M C es w hC hE (length_le_time_of_mem M x w hw))
  have h34 := SRuns.seq h3 h4 (fun s hs a ha => by
    have := supp_sample ha
    rw [ProbComp.eval_map] at this
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp this
    exact ⟨w, hw, rfl⟩)
  have h234 := SRuns.seq h2 h34 (fun s hs a ha => supp_pure ha)
  have h1234 := SRuns.seq h1 h234 (fun s hs a ha => supp_pure ha)
  rw [layout_G]
  apply sruns_congr h1234
  intro _ _ σ O u
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,PMF.pure_bind,
    ProbOracleComp.runWith_sample,PMF.bind_map,ProbComp.eval_map,PMF.map_comp,
    Function.comp_apply,program]
  simp only [s3,G_comp,embedF_G]
  rw [← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro w hw
  simp only [Function.comp_apply,G_comp,embedF_G,N,C]

theorem opened (M : Machine) (L E : ℕ) (q es : List Bool) (hE : es.length ≤ E) :
    SRuns (liftOps (ops' := 1) (phases L E M)) (tT L E M)
      (fun s => s = Inline.layout q [] es)
      (fun _ => ProbOracleComp.sample (program M L E q es)) := (closed M L E q es hE).lift

end Foundations.Yao.HandlerLocal
