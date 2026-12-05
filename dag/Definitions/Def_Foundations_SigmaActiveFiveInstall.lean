import Definitions.Def_Foundations_SigmaActiveFiveCap
import Definitions.Def_Foundations_SigmaActiveFiveCost

/-! Install a capped, reachable representation of player sessions. The
compiler's local proof obligations range only over the chosen bank invariant,
which may constrain stored state lengths and the number of sessions. -/
set_option maxHeartbeats 2400000
namespace Foundations.SigmaActiveFiveInstall
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR SchnorrIDR CSM NonceRouteWorkspace
open SigmaActiveFive
variable {τ : Type}
structure BankLaws (v : Parts) (T N L : ℕ) (P : Proc) (valid : W → Prop) : Prop where
  fits : ∀ w,valid w → w.length≤N+1
  local_run : ∀ o q s,q.length≤T → valid s.2 →
    (v.get o).run (encodeTuple [IDRelayTape.enc s,q])=
      (P o q s).map (fun z => encodeTuple [z.1,IDRelayTape.enc z.2])
  preserves : ∀ o q s,q.length≤T → valid s.2 → ∀ z∈(P o q s).support,z.1.length≤L ∧ valid z.2.2
theorem local_runs (v : Parts) (T N L : ℕ) (P : Proc) (valid : W → Prop) (h : BankLaws v T N L P valid) (O : IDRelayTape.Host τ)
    (o : Fin 2) (q : W) (s : IDRelayTape.S) (hq : q.length≤T) (hs : valid s.2) :
    Relay.FwdRuns O (localPort v T N L o) (Inline.layout q [] (IDRelayTape.enc s))
      (fun u => (P o q s).map fun z => (Inline.layout q z.1 (IDRelayTape.enc z.2),u)) := by
  let cap := nn (C T N L)
  have lw : 4096*(T+N+L+4)≤cap := by dsimp [cap,C,span];rw [width_eq];omega
  have mt : (v.get o).time≤space v T N L := by
    have a := v.start.time_le_cost
    have b := v.answer.time_le_cost
    fin_cases o <;> simp [Parts.get,space] <;> omega
  have se : (IDRelayTape.enc s).length≤N+2 := by simpa [IDRelayTape.enc,good] using Nat.succ_le_succ (h.fits _ hs)
  have cut : q.take (T+1)=q := List.take_of_length_le (by omega)
  let μ := (P o q s).map fun z => (z.1,IDRelayTape.enc z.2)
  have x := LocalRoutine.runs_step (C T N L) O (pad v) (v.get o) (fits v o) T (space v T N L) q (IDRelayTape.enc s)
    (by omega) (by omega) (by unfold space;omega) mt
    (by simp [LocalRoutine.input,cut,GGM.length_encodeTuple',space];dsimp [cap] at lw;omega) μ
    (by simpa only [μ,LocalRoutine.input,cut,ite_false,Bool.false_eq_true,PMF.map_comp,Function.comp_def] using h.local_run o q s hq hs)
    (by intro z hz;obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        obtain ⟨a,b⟩ := h.preserves o q s hq hs _ hr
        have b := h.fits _ b;simp only [IDRelayTape.enc,List.length_cons];constructor <;> omega)
  simpa only [localPort,μ,PMF.map_comp,Function.comp_def] using x

theorem run (v : Parts) (N L : ℕ) (A : Machine 5) (P : Proc) (valid : W → Prop) (h : BankLaws v A.time N L P valid)
    (init : IDRelayTape.S) (hi : valid init.2) (O : IDRelayTape.Host τ) (input : W) (u : τ) :
    (machine v N L A init).runWith O input u=
      (A.runWith (joint P L O) input (init,u)).map fun r => (r.1,r.2.2) := by
  apply InlineFwd.runWith_fwdMachine (ports v A.time N L) A _ _ L O IDRelayTape.enc (fun s => valid s.2)
  · intro i;exact Finset.single_le_sum (f:=fun j => (ports v A.time N L j).time) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · intro i q s hq hs
    fin_cases i
    · change Relay.FwdRuns O (localPort v A.time N L 0) _ (fun t => ((P 0 q s).map (fun z => (z.1,(z.2,t)))).map _)
      simpa only [PMF.map_comp,Function.comp_def] using local_runs v _ _ _ P valid h O 0 q s hq hs
    · change Relay.FwdRuns O (localPort v A.time N L 1) _ (fun t => ((P 1 q s).map (fun z => (z.1,(z.2,t)))).map _)
      simpa only [PMF.map_comp,Function.comp_def] using local_runs v _ _ _ P valid h O 1 q s hq hs
    · exact IDRelayTape.forwarding (pad v) _ _ _ O 0 q s hq (h.fits _ hs)
    · exact IDRelayTape.forwarding (pad v) _ _ _ O 1 q s hq (h.fits _ hs)
    · exact IDRelayTape.forwarding (pad v) _ _ _ O 2 q s hq (h.fits _ hs)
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


theorem active (p : ID.Params) (I : Impl ID.sig) (M : Machine) (vk sk : W) (A : Machine 5) (w : W)
    (v : Parts) (N : ℕ) (valid : W → Prop) (init : valid []) (h : BankLaws v A.time N
      (IDRelayGame.replyLimit I M) (SigmaActiveFiveCap.proc A.time p I sk) valid) :
    ((machine v N (IDRelayGame.replyLimit I M) A (false,[])).runWith (SchnorrID.odir p I vk sk) w {}).map
      (fun r => (r.1,r.2.won)) =
    ((A.runWith (SigmaActiveFiveGame.active p I vk sk) w {}).map fun r => (r.1,r.2.won)) := by
  rw [run _ _ _ _ _ valid h _ init _ _ _,PMF.map_comp]
  exact SigmaActiveFiveCap.projected p I M vk sk A w
end Foundations.SigmaActiveFiveInstall
