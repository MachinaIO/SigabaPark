import Definitions.Def_Foundations_Yao_HandlerForward

/-! A forwarding routine retains an arbitrary bounded private word while
prefetching a public schedule. It then invokes a closed machine on the query
and augmented state and installs both the response and new private word. -/
namespace Foundations.Yao.AuthRedHandler
open SigabaNeo SigabaNeo.Tape Cslib Turing MRoutine EtMR ElGamalM GGMRoutine Garbling

abbrev W := List Bool
def extra (zs : List W) (l E : ℕ) := E+zs.length*(2*l+1)

noncomputable def routine (M : Machine) (T E l : ℕ) (zs : List W) : Relay.FwdRoutine (nT M) 1 :=
  let B := T+E
  let H := HandlerPrefix.machine M l B zs
  let K := liftOps (ops' := 1) (phases T (extra zs l E) M)
  fwdF (H.seq K) ((HostBatch.batch l B zs).time + tT T (extra zs l E) M)

noncomputable def work (M : Machine) (T E : ℕ) (q : W) (v : Store (nT M)) :
    ProbOracleComp (fun _ : Fin 1 × W => W) (Store (nT M)) :=
  ProbOracleComp.sample (HandlerLocal.program M T E q (v 2))

theorem runs (M : Machine) (T E l : ℕ) (zs : List W) (q s : W) (hq : q.length ≤ T)
    (hs : s.length ≤ E) {σ : Type} (O : Fin 1 × W → StateT σ PMF W) :
    Relay.FwdRuns O (routine M T E l zs) (HandlerPrefix.layout M q s)
      (fun u => ProbOracleComp.runWith O
        (HandlerPrefix.prog M l zs q s >>= work M T (extra zs l E) q) u) := by
  have h₁ := HandlerPrefix.runs M l (T+E) zs q s (by omega) (by omega)
  have h₂ : SRuns (liftOps (ops' := 1) (phases T (extra zs l E) M)) (tT T (extra zs l E) M)
      (fun v => ∃ es : W, v = HandlerPrefix.layout M q es ∧ es.length ≤ extra zs l E)
      (work M T (extra zs l E) q) := by
    rintro v ⟨es,rfl,he⟩
    exact HandlerLocal.opened M T _ q es he _ rfl
  have h₃ := h₁.seq h₂ (by
    intro v hv w hw
    obtain ⟨es,he,hl⟩ := HandlerPrefix.supp_prog hw
    exact ⟨es,he,by unfold extra;omega⟩)
  exact fwdRuns_of_sruns O _ _ h₃ _ rfl

def pack (v : W × W) := encodeTuple [v.1,v.2]

theorem realizes (M : Machine) (T E n l : ℕ) (zs : List W) (hw : ∀ z ∈ zs, z.length = n)
    (h : W → W) (q s : W) (hq : q.length ≤ T) (hs : s.length ≤ E) (μ : PMF (W × W))
    (hl : M.run (encodeTuple [q,s ++ HostBatch.reply h l zs]) = μ.map pack) :
    Relay.FwdRuns (PRF.evalOracle n (fun z => PMF.pure (h z))) (routine M T E l zs)
      (HandlerPrefix.layout M q s) (fun u => μ.map fun r => (Inline.layout q r.1 r.2,u)) := by
  let O := PRF.evalOracle n (fun z => PMF.pure (h z))
  let es := s ++ HostBatch.reply h l zs
  have hp (u : Unit) : ProbOracleComp.runWith O (HandlerPrefix.prog M l zs q s) u =
      PMF.pure (HandlerPrefix.layout M q es,u) := by
    rw [HandlerPrefix.prog,ProbOracleComp.runWith_map,HostBatch.pure_effects _ n _ _ hw,PMF.pure_map]
    simp [HandlerPrefix.replace,es]
  have spec := runs M T E l zs q s hq hs O
  convert spec using 1
  funext u
  rw [ProbOracleComp.runWith_bind,hp,PMF.pure_bind]
  change _ = ProbOracleComp.runWith O (ProbOracleComp.sample
    (HandlerLocal.program M T (extra zs l E) q es)) u
  rw [ProbOracleComp.runWith_sample,HandlerLocal.program,ProbComp.eval_map,PMF.map_comp,
    List.take_of_length_le (by omega : q.length ≤ T+1)]
  change _ = PMF.map _ (M.run (encodeTuple [q,es]))
  rw [hl,PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  intro v hv
  have hh : pack v ∈ (M.run (encodeTuple [q,es])).support := by
    rw [hl];exact (PMF.mem_support_map_iff ..).mpr ⟨v,hv,rfl⟩
  have hlen := length_le_time_of_mem M _ _ hh
  simp only [pack,GGMRoutine.len_pair] at hlen
  simp only [Function.comp_apply,pack]
  rw [run_stC (NN T (extra zs l E) M) q es v.1 v.2 (by unfold NN;omega) (by unfold NN;omega),← layout_G]

end Foundations.Yao.AuthRedHandler
