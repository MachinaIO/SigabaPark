import Definitions.Def_Foundations_KeyedMachineRelay

/-! A stateful query packet machine for guarded-prefix and nonce-pad reductions. -/
namespace Foundations.GuardedStateRelay
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open MRoutine EtMR GGMRoutine Yao.HandlerLocal NMAC.Forward
abbrev W := List Bool
noncomputable def port (P : Machine) (S E B : ℕ) :=
  fwdF ((liftOps (ops':=1) (phases S E P)).seq (tailPhase P)) (tT S E P+tailTime B S E)

theorem call {σ : Type} (P : Machine) (S E B : ℕ) (O : Fin 1 × W → StateT σ PMF W)
    (q log x next : W) (hq : q.length≤S) (hl : log.length≤E) (hx : x.length≤B) (hn : next.length≤E)
    (hp : P.run (encodeTuple [q,log])=PMF.pure (encodeTuple [NMAC.ComparePhase.request x S,next]))
    (len : ∀ u,∀ z ∈ (O (0,x) u).support,z.1.length≤S) :
    Relay.FwdRuns O (port P S E B) (Inline.layout q [] log)
      (fun u => (O (0,x) u).map fun z => (Inline.layout q z.1 next,z.2)) := by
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
  have h12 := h1.seq (runs_tail P B S E) (by
    intro v hv w hw
    have mem := supp_sample hw
    change w ∈ (ProbComp.eval draw).support at mem
    rw [hd,PMF.mem_support_pure_iff] at mem
    subst w;exact ⟨q,x,next,hx,hn,rfl⟩)
  have hh := fwdRuns_of_sruns O _ _ h12 _ rfl
  convert hh using 1 <;> try rfl
  symm
  change (fun u => ProbOracleComp.runWith O ((ProbOracleComp.sample draw) >>= tailLaw P S) u)=_
  funext u
  rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,hd,PMF.pure_map,PMF.pure_bind]
  simp only [store,tailLaw,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,G_eW,G_zero,
    lv,ite_true,read_request]
  apply Probability.PMF.map_congr_on_support
  intro z hz
  simp [Prod.map,layout_G,List.take_of_length_le (len u z hz)]


noncomputable def reduction (P : Machine) (S E B : ℕ) (ws : W) (A : Machine 1) :=
  let R := port P S E B
  InlineFwd.fwdMachine (fun _ : Fin 1 => R) A ws R.time S
theorem law {σ Z : Type} (P : Machine) (S E B : ℕ) (A : Machine 1) (O : Fin 1 × W → StateT σ PMF W)
    (enc : Z → W) (ok : Z → Prop) (start : Z) (good : ok start) (route : W → Z → W × Z)
    (clock : A.time≤S) (storage : ∀ s,ok s → (enc s).length≤E)
    (bounded : ∀ q s,q.length≤A.time → ok s → (route q s).1.length≤B ∧ ok (route q s).2)
    (packet : ∀ q s,q.length≤A.time → ok s → P.run (encodeTuple [q,enc s])=
      PMF.pure (encodeTuple [NMAC.ComparePhase.request (route q s).1 S,enc (route q s).2]))
    (out : ∀ q u,∀ z ∈ (O (0,q) u).support,z.1.length≤S) (x : W) (u : σ) :
    let joint := fun (j : Fin 1 × W) (st : Z × σ) =>
      (O (0,(route j.2 st.1).1) st.2).map fun a => (a.1,(route j.2 st.1).2,a.2)
    (reduction P S E B (enc start) A).runWith O x u=
      (A.runWith joint x (start,u)).map (fun z => (z.1,z.2.2)) := by
  apply InlineFwd.runWith_fwdMachine _ _ _ _ _ O enc ok _ (fun _ => le_rfl) _ _ start good rfl
  · intro o q s hq hs
    have b := bounded q s hq hs
    simpa only [PMF.map_comp,Function.comp_def] using call P S E B O q (enc s) _ _
      (hq.trans clock) (storage s hs) b.1 (storage _ b.2) (packet q s hq hs) (out _)
  · intro o q s v hq hs a ha
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    exact ⟨(bounded q s hq hs).2,out _ _ z hz⟩

theorem cost (P : Machine) (S E B : ℕ) (ws : W) (A : Machine 1) :
    (reduction P S E B ws A).cost≤InlineFwd.fwdFactor0 (fun _ : Fin 1 => port P S E B)
      (port P S E B).time S ws.length*InlineFwd.wsFactor ws.length*A.cost := InlineFwd.cost_fwdMachine_le ..
end Foundations.GuardedStateRelay
