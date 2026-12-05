import Definitions.Def_Foundations_IDRelayGame
import Definitions.Def_Foundations_IDRelayCost
import Definitions.Def_Foundations_NonceRouteWorkspace

/-! A five-channel active adversary becomes a three-channel impersonator.
Two local, stateful machines implement the prover sessions. The begin
operation also records the phase bit in their shared private state. -/
set_option maxHeartbeats 2500000
namespace Foundations.SigmaActiveFive
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR SchnorrIDR CSM NonceRouteWorkspace
abbrev W := List Bool
structure Parts where
  start : Machine
  answer : Machine
def Parts.get (v : Parts) (o : Fin 2) := ![v.start,v.answer] o
noncomputable def pad (v : Parts) := if v.start.tapes≤v.answer.tapes then v.answer else v.start
theorem fits (v : Parts) (o : Fin 2) : (v.get o).tapes≤(pad v).tapes := by
  fin_cases o
  all_goals simp [Parts.get,pad];split <;> omega
def span (T N L : ℕ) := T+N+L+4
noncomputable def C (T N L : ℕ) := carrier (span T N L)
noncomputable def space (v : Parts) (T N L : ℕ) := 4*nn (C T N L)+v.start.cost+v.answer.cost+4
noncomputable def localPort (v : Parts) (T N L : ℕ) (o : Fin 2) :=
  LocalRoutine.routine (C T N L) 3 (pad v) (v.get o) (fits v o) T (space v T N L) false

noncomputable def ports (v : Parts) (T N L : ℕ) : Fin 5 → Relay.FwdRoutine (nT (pad v)) 3 :=
  let f := fun op b => fR (pad v) op T T T L (IDRelayTape.maxWidth T N) (IDRelayTape.budget (pad v) T N L) b
  ![localPort v T N L 0,localPort v T N L 1,f 0 true,f 1 false,f 2 false]

noncomputable def clock (v : Parts) (T N L : ℕ) := ∑ i,(ports v T N L i).time
noncomputable def machine (v : Parts) (N L : ℕ) (A : Machine 5) (init : IDRelayTape.S) : Machine 3 :=
  InlineFwd.fwdMachine (ports v A.time N L) A (IDRelayTape.enc init) (clock v A.time N L) L

abbrev Proc := Fin 2 → W → IDRelayTape.S → PMF (W × IDRelayTape.S)
def good (N : ℕ) (s : IDRelayTape.S) := s.2.length≤N+1
structure Implements (v : Parts) (T N L : ℕ) (P : Proc) : Prop where
  local_run : ∀ o q s,q.length≤T → good N s →
    (v.get o).run (encodeTuple [IDRelayTape.enc s,q])=
      (P o q s).map (fun z => encodeTuple [z.1,IDRelayTape.enc z.2])
  preserves : ∀ o q s,q.length≤T → good N s → ∀ z∈(P o q s).support,z.1.length≤L ∧ good N z.2

variable {τ : Type}
noncomputable def joint (P : Proc) (L : ℕ) (O : IDRelayTape.Host τ) (q : Fin 5 × W) (u : IDRelayTape.S × τ) :=
  let localCall := fun o => (P o q.2 u.1).map fun z => (z.1,(z.2,u.2))
  ![localCall 0,localCall 1,IDRelayTape.forward O L 0 q.2 u.1 u.2,
    IDRelayTape.forward O L 1 q.2 u.1 u.2,IDRelayTape.forward O L 2 q.2 u.1 u.2] q.1

theorem local_runs (v : Parts) (T N L : ℕ) (P : Proc) (h : Implements v T N L P) (O : IDRelayTape.Host τ)
    (o : Fin 2) (q : W) (s : IDRelayTape.S) (hq : q.length≤T) (hs : good N s) :
    Relay.FwdRuns O (localPort v T N L o) (Inline.layout q [] (IDRelayTape.enc s))
      (fun u => (P o q s).map fun z => (Inline.layout q z.1 (IDRelayTape.enc z.2),u)) := by
  let cap := nn (C T N L)
  have lw : 4096*(T+N+L+4)≤cap := by dsimp [cap,C,span];rw [width_eq];omega
  have mt : (v.get o).time≤space v T N L := by
    have a := v.start.time_le_cost
    have b := v.answer.time_le_cost
    fin_cases o <;> simp [Parts.get,space] <;> omega
  have se : (IDRelayTape.enc s).length≤N+2 := by simpa [IDRelayTape.enc,good] using Nat.succ_le_succ hs
  have cut : q.take (T+1)=q := List.take_of_length_le (by omega)
  let μ := (P o q s).map fun z => (z.1,IDRelayTape.enc z.2)
  have x := LocalRoutine.runs_step (C T N L) O (pad v) (v.get o) (fits v o) T (space v T N L) q (IDRelayTape.enc s)
    (by omega) (by omega) (by unfold space;omega) mt
    (by simp [LocalRoutine.input,cut,GGM.length_encodeTuple',space];dsimp [cap] at lw;omega) μ
    (by simpa only [μ,LocalRoutine.input,cut,ite_false,Bool.false_eq_true,PMF.map_comp,Function.comp_def] using h.local_run o q s hq hs)
    (by intro z hz;obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        obtain ⟨a,b⟩ := h.preserves o q s hq hs _ hr
        unfold good at b;simp only [IDRelayTape.enc,List.length_cons];constructor <;> omega)
  simpa only [localPort,μ,PMF.map_comp,Function.comp_def] using x

theorem run (v : Parts) (N L : ℕ) (A : Machine 5) (P : Proc) (h : Implements v A.time N L P)
    (init : IDRelayTape.S) (hi : good N init) (O : IDRelayTape.Host τ) (input : W) (u : τ) :
    (machine v N L A init).runWith O input u=
      (A.runWith (joint P L O) input (init,u)).map fun r => (r.1,r.2.2) := by
  apply InlineFwd.runWith_fwdMachine (ports v A.time N L) A _ _ L O IDRelayTape.enc (good N)
  · intro i;exact Finset.single_le_sum (f:=fun j => (ports v A.time N L j).time) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · intro i q s hq hs
    fin_cases i
    · change Relay.FwdRuns O (localPort v A.time N L 0) _ (fun t => ((P 0 q s).map (fun z => (z.1,(z.2,t)))).map _)
      simpa only [PMF.map_comp,Function.comp_def] using local_runs v _ _ _ P h O 0 q s hq hs
    · change Relay.FwdRuns O (localPort v A.time N L 1) _ (fun t => ((P 1 q s).map (fun z => (z.1,(z.2,t)))).map _)
      simpa only [PMF.map_comp,Function.comp_def] using local_runs v _ _ _ P h O 1 q s hq hs
    · exact IDRelayTape.forwarding (pad v) _ _ _ O 0 q s hq hs
    · exact IDRelayTape.forwarding (pad v) _ _ _ O 1 q s hq hs
    · exact IDRelayTape.forwarding (pad v) _ _ _ O 2 q s hq hs
  · intro i q s u hq hs r hr
    fin_cases i
    all_goals first
      | change r∈((P _ q s).map _).support at hr
        rw [PMF.mem_support_map_iff] at hr
        obtain ⟨z,hz,rfl⟩ := hr
        exact (h.preserves _ q s hq hs _ hz).symm
      | change r∈((_ : PMF (W × τ)).map _).support at hr
        rw [PMF.mem_support_map_iff] at hr
        obtain ⟨z,hz,rfl⟩ := hr
        exact ⟨hs,List.length_take_le ..⟩
  · exact hi
  · rfl

end Foundations.SigmaActiveFive
