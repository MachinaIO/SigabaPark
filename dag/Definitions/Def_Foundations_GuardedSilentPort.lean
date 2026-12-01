import Definitions.Def_Foundations_GuardedPrefixHost

/-! The guarded port skips the host query whenever the encoded next journal is empty. -/
namespace Foundations.GuardedSilentPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open MRoutine EtMR GGMRoutine Yao.HandlerLocal NMAC.Forward
abbrev W := List Bool
noncomputable def skip (P : Machine) := liftOps (ops':=1) (viewPhase P NMAC.Forward.install)
def skipTime (B S E : ℕ) := timeBoundT NMAC.Forward.install (fun _ => 2*B+S+E+2)
noncomputable def port (P : Machine) (S E B : ℕ) :=
  fwdF ((liftOps (ops':=1) (phases S E P)).seq
    (MultiTapePTM.branch (eW P 2) (tailPhase P) (skip P)))
    (tT S E P+(max (tailTime B S E) (skipTime B S E)+1))

theorem call {σ : Type} (P : Machine) (S E B : ℕ) (O : Fin 1 × W → StateT σ PMF W)
    (q log x next : W) (hq : q.length≤S) (hl : log.length≤E) (hx : x.length≤B) (hn : next.length≤E)
    (hp : P.run (encodeTuple [q,log])=PMF.pure (encodeTuple [NMAC.ComparePhase.request x S,next]))
    (len : ∀ u,∀ z ∈ (O (0,x) u).support,z.1.length≤S) :
    Relay.FwdRuns O (port P S E B) (Inline.layout q [] log)
      (fun u => if next=[] then PMF.pure (Inline.layout q [] [],u) else
        (O (0,x) u).map fun z => (Inline.layout q z.1 next,z.2)) := by
  let draw := program P S E q log
  let store := G P q (lv (NMAC.ComparePhase.request x S) next)
  have ht : q.take (S+1)=q := List.take_of_length_le (by omega)
  have hd : ProbComp.eval draw=PMF.pure store := by
    simp only [draw,program,ProbComp.eval_map,ht]
    change (P.run (encodeTuple [q,log])).map _=_
    rw [hp,PMF.pure_map]
    have mem : encodeTuple [NMAC.ComparePhase.request x S,next] ∈ (P.run (encodeTuple [q,log])).support := by simp [hp]
    have bound := MLoop.length_le_time_of_mem_run _ _ _ mem
    rw [GGMRoutine.len_pair] at bound
    change PMF.pure (G P q ((GGMRoutine.stC (NN S E P)).run
      (Function.update (GGMRoutine.vA q log) 41 (encodeTuple [NMAC.ComparePhase.request x S,next])))) = _
    rw [GGMRoutine.run_stC _ _ _ _ _ (by unfold NN;omega) (by unfold NN;omega)]
  have h1 := opened P S E q log hl
  have callRun := (runs_tail P B S E).mono (Nat.le_max_left _ (skipTime B S E))
    (P':=fun s => s=store) (by rintro _ rfl;exact ⟨q,x,next,hx,hn,rfl⟩)
  have silent := ((srunsView P NMAC.Forward.install (ElGamalM.wf_of_lf _ (show NMAC.Forward.install.LoopFree from ⟨trivial,trivial⟩))
      (fun _ => 2*B+S+E+2)).lift (ops':=1)).mono (Nat.le_max_right (tailTime B S E) (skipTime B S E))
      (P':=fun s => s=store) (by
        rintro _ rfl i
        simp [store,G_eW,lv,NMAC.ComparePhase.request,length_frame,Function.update_apply]
        split_ifs <;> simp_all <;> omega)
  have mid := SRuns.branch (eW P 2) callRun silent
  have h12 := h1.seq mid (by
    intro v hv w hw
    have mem := supp_sample hw
    change w ∈ (ProbComp.eval draw).support at mem
    rw [hd,PMF.mem_support_pure_iff] at mem
    subst w;exact ⟨fun _ => rfl,fun _ => rfl⟩)
  have hh := fwdRuns_of_sruns O _ _ h12 _ rfl
  convert hh using 1 <;> try rfl
  funext u
  change _ = ProbOracleComp.runWith O ((ProbOracleComp.sample draw) >>= _) u
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,hd,PMF.pure_map,PMF.pure_bind]
  rw [show store (eW P 2)=next from (G_eW ..).trans rfl]
  by_cases stop : next=[]
  · subst next
    simp only [ite_true,ProbOracleComp.runWith_sample,ProbComp.eval_map,denote_eq_run_of_coinFree NMAC.Forward.install (by rfl),
      ProbComp.eval_pure,PMF.pure_map,store,G_comp,embedF_G]
    congr 2
    rw [layout_G (Mc:=P)]
    congr 1
    funext i
    by_cases a : i=1 <;> by_cases b : i=3 <;>
      simp [NMAC.Forward.install,run_seq,run_prim,Prim.apply,lv,Function.update_apply,a,b]
  · simp (config:={decide:=true}) only [stop,ite_false,store,tailLaw,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,G_eW,G_zero,
      lv,ite_true,read_request]
    apply Probability.PMF.map_congr_on_support
    intro z hz
    simp [Prod.map,layout_G,List.take_of_length_le (len u z hz)]
end Foundations.GuardedSilentPort
