import Definitions.Def_Foundations_CramerShoup_RedCommit
import Definitions.Def_Foundations_PKE_HybridEncBranches

/-! # Executing machine and oracle phases on a shared reduction layout

The simulated query on tape zero can be arbitrarily long. A prefix phase copies
only the cells needed by the reduction. Local machines with different tape
counts use one enclosing layout, and an external query preserves its saved view.
-/
namespace Foundations.CSM.QueryPhase
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine EtMR ElGamalM

abbrev Call {n ops : ℕ} := ProbOracleComp (fun _ : Fin ops × List Bool => List Bool) (Store n)
abbrev At {n ops : ℕ} {S : Type} (m : MultiTapePTM n Bool S (Fin ops)) (t : ℕ)
    (s : Store n) (c : Call (n := n) (ops := ops)) :=
  m.RunsWords [] s [] t c id (fun _ => [])

noncomputable def view (ops : ℕ) (M : Machine) (P : Prog 42) :=
  liftOps (ops' := ops) (viewPhase M P)

theorem at_view (ops : ℕ) (M : Machine) (P : Prog 42) (hl : P.LoopFree) (hc : P.CoinFree)
    (B : ℕ) (q : List Bool) (v : Store 42) (hv : Tape.Fits v (fun _ => B)) :
    At (view ops M P) (timeBoundT P (fun _ => B)) (G M q v) (pure (G M q (P.run v))) := by
  have h := ((srunsView M P (wf_of_lf P hl) (fun _ => B)).lift (ops' := ops)) (G M q v)
    (by simpa only [G_comp] using hv)
  dsimp only at h
  rw [G_comp,denote_eq_run_of_coinFree P hc,map_pure,embedF_G,ProbOracleComp.sample_pure] at h
  exact h

theorem at_take (ops : ℕ) (M : Machine) (L : ℕ) (q st : List Bool) :
    At (takePhase (Op := Fin ops) L (eT M)) (takeTime L) (G M q (lv [] st))
      (pure (G M q (Function.update (lv [] st) 39 (q.take (L+1))))) := by
  have h := srunsTake (Op := Fin ops) L (eT M) (G M q (lv [] st)) (by simp [eT_out,eT_2,lv])
  simpa only [SchnorrIDR.take_upd] using h

noncomputable def work (ops : ℕ) (Mc M : Machine) (h : M.tapes ≤ Mc.tapes) :=
  liftOps (ops' := ops) (machPhase M (HashSignS.ePad Mc M h))

theorem at_work (ops : ℕ) (Mc M : Machine) (ht : M.tapes ≤ Mc.tapes) (q : List Bool)
    (v : Store 42) (h41 : v 41 = []) :
    At (work ops Mc M ht) (machTime M) (G Mc q v)
      ((fun r => G Mc q (Function.update v 41 r)) <$>
        ProbOracleComp.sample (PKE.HybridRelay.drawLocal M (v 40))) := by
  let e := HashSignS.ePad Mc M ht
  have hb : ∀ i, i ≠ inW M → G Mc q v (e i) = [] := by
    intro i hi
    by_cases ho : i = outW M
    · subst i; simp [e,HashSignS.ePad_outW,h41]
    · apply G_big
      rw [show (e i).val = _ from HashSignS.ePad_other Mc M ht i hi ho]; omega
  have h := ((srunsMach M e).lift (ops' := ops)) _ hb
  simpa only [work,PKE.HybridRelay.drawLocal,At,e,HashSignS.ePad_inW,HashSignS.ePad_outW,G_eW,update_G,
    ProbOracleComp.sample_map] using h

theorem at_query {ops : ℕ} (M : Machine) (op : Fin ops) (lim B : ℕ) (q w : List Bool) (v : Store 42)
    (hi : v 36 = MultiTapeTM.frame w ++ List.replicate lim true) (hw : w.length ≤ B)
    (ho : v 37 = []) (hm : v 35 = []) :
    At (queryPhase op (eQ M)) (queryTime B lim) (G M q v)
      ((fun r : List Bool => G M q (Function.update v 37 (r.take lim))) <$>
        ProbOracleComp.query (op,w)) := by
  have h := srunsQuery op (eQ M) lim B (fun _ => w) (G M q v)
    (by simp [eQ_in,eQ_out,eQ_2,hi,hw,ho,hm])
  simpa only [eQ_out,update_G] using h

section
variable {n ops : ℕ} {U V : Type} {m : MultiTapePTM n Bool U (Fin ops)}
  {m' : MultiTapePTM n Bool V (Fin ops)} {t t' : ℕ} {s z : Store n}

theorem thenPure (h : At m t s (pure z)) {c : Call (n := n) (ops := ops)}
    (h' : At m' t' z c) : At (m.seq m') (t+t') s c := by
  have a : SRuns m t (fun v => v = s) (fun _ => pure z) := by rintro _ rfl; exact h
  have b : SRuns m' t' (fun v => v = z) (fun _ => c) := by rintro _ rfl; exact h'
  simpa only [pure_bind] using a.seq b (fun _ _ _ hz => supp_pure hz) s rfl

theorem thenSample {α : Type} (d : ProbComp α) (f : α → Store n) (g : Store n → Call (ops := ops))
    (h : At m t s (f <$> ProbOracleComp.sample d))
    (h' : ∀ x ∈ (ProbComp.eval d).support, At m' t' (f x) (g (f x))) :
    At (m.seq m') (t+t') s (ProbOracleComp.sample d >>= fun x => g (f x)) := by
  have a : SRuns m t (fun v => v = s) (fun _ => f <$> ProbOracleComp.sample d) := by rintro _ rfl; exact h
  have b : SRuns m' t' (fun v => ∃ x ∈ (ProbComp.eval d).support, v = f x) g := by
    rintro _ ⟨x,hx,rfl⟩; exact h' x hx
  simpa only [bind_map_left] using a.seq b (by
    intro _ _ y hy; obtain ⟨x,hx,rfl⟩ := supp_map hy; exact ⟨x,supp_sample hx,rfl⟩) s rfl

theorem thenReply (op : Fin ops) (w : List Bool) (f : List Bool → Store n) (g : Store n → Call (ops := ops))
    (h : At m t s (f <$> ProbOracleComp.query (op,w))) (h' : ∀ x, At m' t' (f x) (g (f x))) :
    At (m.seq m') (t+t') s (ProbOracleComp.query (op,w) >>= fun x => g (f x)) := by
  have a : SRuns m t (fun v => v = s) (fun _ => f <$> ProbOracleComp.query (op,w)) := by rintro _ rfl; exact h
  have b : SRuns m' t' (fun v => ∃ x, v = f x) g := by rintro _ ⟨x,rfl⟩; exact h' x
  simpa only [bind_map_left] using a.seq b (by
    intro _ _ y hy; obtain ⟨x,_,rfl⟩ := supp_map hy; exact ⟨x,rfl⟩) s rfl
end

end Foundations.CSM.QueryPhase
