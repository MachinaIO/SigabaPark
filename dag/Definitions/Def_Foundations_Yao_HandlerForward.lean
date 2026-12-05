import Definitions.Def_Foundations_Yao_HandlerPrefix
import Definitions.Def_Foundations_Yao_HandlerSeed

/-! The compiled forwarding handler first reads the schedule of host replies.
Its local machine then samples the coins, runs the deterministic residual
kernel and installs the decoded answer and next state. -/

namespace Foundations.Yao.HandlerForward
open SigabaNeo SigabaNeo.Tape Cslib Turing MRoutine EtMR ElGamalM GGMRoutine Garbling

noncomputable def handler (p : Params) (ι κ T : ℕ) (M : Machine) : Relay.FwdRoutine (nT M) 1 :=
  let zs := HostBatch.points ι p.gates
  let P := HandlerPrefix.machine M (κ+1) (T+1) zs
  let Q := liftOps (ops' := 1) (phases T (HandlerSeed.L κ p.gates) M)
  fwdF (P.seq Q) ((HostBatch.batch (κ+1) (T+1) zs).time + tT T (HandlerSeed.L κ p.gates) M)

noncomputable def work (p : Params) (κ T : ℕ) (M : Machine) (q : List Bool) (v : Store (nT M)) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Store (nT M)) :=
  ProbOracleComp.sample (HandlerLocal.program M T (HandlerSeed.L κ p.gates) q (v 2))

theorem specification (p : Params) (ι κ T : ℕ) (M : Machine) (q : List Bool) (s : Bool)
    (hq : q.length ≤ T) {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool)) :
    Relay.FwdRuns O (handler p ι κ T M) (HandlerPrefix.layout M q [s])
      (fun u => ProbOracleComp.runWith O (HandlerPrefix.prog M (κ+1) (HostBatch.points ι p.gates) q [s]
        >>= work p κ T M q) u) := by
  let zs := HostBatch.points ι p.gates
  let E := HandlerSeed.L κ p.gates
  have h₁ := HandlerPrefix.runs M (κ+1) (T+1) zs q [s] (by omega) (by simp)
  have h₂ : SRuns (liftOps (ops' := 1) (phases T E M)) (tT T E M)
      (fun v => ∃ es : List Bool, v = HandlerPrefix.layout M q es ∧ es.length ≤ E)
      (work p κ T M q) := by
    intro v hv
    obtain ⟨es,rfl,he⟩ := hv
    exact HandlerLocal.opened M T E q es he _ rfl
  have h₃ := h₁.seq h₂ (by
    intro v hv w hw
    obtain ⟨es,he,hl⟩ := HandlerPrefix.supp_prog hw
    exact ⟨es,he,by simpa [E,HandlerSeed.L,zs,HostBatch.points_length] using hl⟩)
  exact fwdRuns_of_sruns O _ _ h₃ _ rfl

theorem realizes {p : Params} {ι κ T j : ℕ} {F : List Bool → List Bool → List Bool}
    {b : Bool} {K : Machine} (hk : HandlerSeed.KernelRuns K p ι κ F j b T) :
    StepHandlerRuns (handler p ι κ T (HandlerSeed.localM p κ T K)) p ι κ F j b T := by
  intro h q s hq
  let M := HandlerSeed.localM p κ T K
  let es := s :: HostBatch.reply h (κ+1) (HostBatch.points ι p.gates)
  let E := HandlerSeed.L κ p.gates
  let μ := oneShot p (fun f x => stepAns p ι κ F f (val f x) j h) b (0,q) s
  let O := PRF.evalOracle (ι+3) (fun z => PMF.pure (h z))
  have hd : M.run (encodeTuple [q,es]) = μ.map HandlerSeed.pack := HandlerSeed.law hk q s h hq
  have spec := specification p ι κ T M q s hq O
  change Relay.FwdRuns O _ _ _
  convert spec using 1 <;> try rfl
  funext u
  cases u
  rw [ProbOracleComp.runWith_bind,HandlerPrefix.law,PMF.pure_bind]
  change (μ.map (fun v => (v.1,v.2,()))).map _ =
    ProbOracleComp.runWith O (ProbOracleComp.sample (HandlerLocal.program M T E q es)) ()
  rw [ProbOracleComp.runWith_sample,HandlerLocal.program,ProbComp.eval_map,PMF.map_comp]
  have htake : q.take (T+1) = q := List.take_of_length_le (by omega)
  rw [htake]
  change _ = PMF.map _ (PMF.map _ (M.run (encodeTuple [q,es])))
  rw [hd,PMF.map_comp,PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  intro v hv
  have hw : HandlerSeed.pack v ∈ (M.run (encodeTuple [q,es])).support := by
    rw [hd]; exact (PMF.mem_support_map_iff ..).mpr ⟨v,hv,rfl⟩
  have hl := length_le_time_of_mem M _ _ hw
  simp only [HandlerSeed.pack,GGMRoutine.len_pair,List.length_singleton] at hl
  simp only [Function.comp_apply,HandlerSeed.pack]
  rw [run_stC (NN T E M) q es v.1 [v.2] (by unfold NN; omega) (by simp [NN]),← layout_G]

theorem reduction {p : Params} {ι κ k : ℕ} {F : List Bool → List Bool → List Bool}
    (A : Machine 1) (j : Fin (nW p)) (b : Bool) {K : Machine}
    (hk : HandlerSeed.KernelRuns K p ι κ F j b A.time) :
    ReductionLaw p ι κ F k A
      (reductionMachine (handler p ι κ A.time (HandlerSeed.localM p κ A.time K)) p κ A) j b :=
  reductionLaw_reductionMachine _ _ _ _ _ _ _ _ _ (realizes hk)

end Foundations.Yao.HandlerForward
