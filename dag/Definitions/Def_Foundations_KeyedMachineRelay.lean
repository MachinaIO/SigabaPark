import Definitions.Def_Foundations_KeyedRelayPacket
import Definitions.Def_Foundations_EncodedPRFBudget

/-! # Native query translation with an arbitrary closed-machine evaluator
The implementation allocates the evaluator's work tapes inside each handler.
Host replies and host state are preserved for any stateful probabilistic oracle. -/
namespace Foundations.KeyedMachineRelay
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open MRoutine EtMR GGMRoutine Yao.HandlerLocal NMAC.Forward
open KeyedRelayPacket (W packet packet_law)
open EncodedPRFForward (joined)

noncomputable def routine (M : Machine) (T B L : ℕ) :=
  handler (packet M T (max T L) B) (max T L) 0 B

theorem call {σ : Type} (M : Machine) (T B L : ℕ) (O : Fin 1 × W → StateT σ PMF W) (q x : W)
    (hq : q.length ≤ T) (hx : x.length ≤ B) (hm : M.run q=PMF.pure x)
    (len : ∀ u,∀ z ∈ (O (0,x) u).support,z.1.length ≤ L) :
    Relay.FwdRuns O (routine M T B L) (Inline.layout q [] [])
      (fun u => (O (0,x) u).map fun z => (Inline.layout q z.1 [],z.2)) := by
  let S := max T L
  let P := packet M T S B
  let draw := program P S 1 q []
  let store := G P q (lv (NMAC.ComparePhase.request x S) [])
  have ht : q.take (S+1)=q := List.take_of_length_le (by dsimp [S];omega)
  have hp : P.run (encodeTuple [q,[]])=PMF.pure (encodeTuple [NMAC.ComparePhase.request x S,[]]) :=
    packet_law M T S B q x hq hx hm
  have hd : ProbComp.eval draw=PMF.pure store := by
    simp only [draw,program,ProbComp.eval_map,ht]
    change (P.run (encodeTuple [q,[]])).map _=_
    rw [hp,PMF.pure_map]
    have mem : encodeTuple [NMAC.ComparePhase.request x S,[]] ∈ (P.run (encodeTuple [q,[]])).support := by simp [hp]
    have bound := MLoop.length_le_time_of_mem_run _ _ _ mem
    rw [GGMRoutine.len_pair] at bound
    change PMF.pure (G P q ((GGMRoutine.stC (NN S 1 P)).run
      (Function.update (GGMRoutine.vA q []) 41 (encodeTuple [NMAC.ComparePhase.request x S,[]])))) = _
    rw [GGMRoutine.run_stC _ _ _ _ _ (by unfold NN;omega) (by unfold NN;simp)]
  have h1 := opened P S 1 q [] (by simp)
  have h12 := h1.seq (runs_tail P B S 1) (by
    intro v hv w hw
    have mem := supp_sample hw
    change w ∈ (ProbComp.eval draw).support at mem
    rw [hd,PMF.mem_support_pure_iff] at mem
    subst w;exact ⟨q,x,[],hx,by simp,rfl⟩)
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
  simp [Prod.map,layout_G,List.take_of_length_le ((len u z hz).trans (le_max_right T L)),S,P]

noncomputable def reduction (M : Machine) (A : Machine 1) (B L : ℕ) :=
  let R := routine M A.time B L
  InlineFwd.fwdMachine (fun _ : Fin 1 => R) A [] R.time L

noncomputable def overhead (M : Machine) (T B L : ℕ) :=
  let R := routine M T B L
  InlineFwd.fwdFactor0 (fun _ : Fin 1 => R) R.time L 0 * InlineFwd.wsFactor 0

theorem law {σ : Type} (M : Machine) (e : W → W) (A : Machine 1) (B L : ℕ)
    (computes : ∀ q : W,q.length ≤ A.time → M.run q=PMF.pure (e q))
    (size : ∀ q : W,q.length ≤ A.time → (e q).length ≤ B)
    (O : Fin 1 × W → StateT σ PMF W) (len : ∀ q u,∀ z ∈ (O (0,e q) u).support,z.1.length ≤ L)
    (x : W) (u : σ) :
    (reduction M A B L).cost ≤ overhead M A.time B L*A.cost ∧
    (reduction M A B L).runWith O x u = (A.runWith (joined O e) x ((),u)).map (fun z => (z.1,z.2.2)) := by
  refine ⟨InlineFwd.cost_fwdMachine_le _ ..,?_⟩
  apply InlineFwd.runWith_fwdMachine _ _ _ _ _ O (fun _ => []) (fun _ => True)
    (joined O e) (fun _ => le_rfl) _ _ () trivial rfl
  · intro o q s hq _
    simpa [joined,PMF.map_comp,Function.comp_def] using call M A.time B L O q (e q) hq (size q hq) (computes q hq) (len q)
  · intro o q s t _ _ z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact ⟨trivial,len q t y hy⟩

end Foundations.KeyedMachineRelay
