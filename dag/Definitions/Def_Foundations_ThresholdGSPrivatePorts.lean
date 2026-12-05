import Definitions.Def_Foundations_ThresholdGSLiveSetup
import Definitions.Def_Foundations_ThresholdPaddedPort
import Definitions.Def_Foundations_ThresholdAdaptiveMachine

/-! The physical relay retains the sampled setup packet on a private tape.
It forwards the original host query verbatim and duplicates the private
packet for local postprocessing and for the next oracle call. -/
set_option maxHeartbeats 900000
namespace Foundations.ThresholdGSPrivatePorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM MRoutine EtMR ElGamalM GGMHM GlueP NonceRouteWorkspace
abbrev W := List Bool
abbrev Procs := Fin 2 → Machine
def prep (B : ℕ) : Prog 42 := .prim (.copy 3 1) ⨾ frmL 4 B [1,3] ⨾ frmL 41 (4*B+2) [2,4]
noncomputable def headM (B : ℕ) := parseM [1,2] (prep B) (B+1) (6*B+3)
theorem head_run (B : ℕ) (s q : W) (hs : s.length≤B) (hq : q.length≤B) :
    (headM B).run (encodeTuple [s,q])=PMF.pure (encodeTuple [q,encodeTuple [s,s]]) := by
  rw [headM,run_parseM _ (by unfold Reserved;decide) _ (show (prep B).LoopFree from ⟨trivial,lf_frmL ..,lf_frmL ..⟩)
    (show (prep B).CoinFree from SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..))) _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl <;> omega) (by simp [GGM.length_encodeTuple'];omega)]
  simp only [prep,run_seq,run_prim,Prim.apply]
  rw [run_frmL_full 4 B [1,3] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [ld,updApp] <;> omega),
    run_frmL 41 _ _ _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
  simp [ld,updApp,clrL]

theorem tail_run (B : ℕ) (M : Machine) (a s : W) (ha : a.length≤B) (hs : s.length≤B) :
    (ThresholdGSFlatRelay.tailM B M).run (MultiTapeTM.frame a++encodeTuple [s,s])=
      (M.run (encodeTuple [a,s])).map fun v => encodeTuple [v,s] := by
  have h := ThresholdExchangePackets.run_packet B .reply a s s ha hs hs
  simp only [ThresholdExchangePackets.fields,ThresholdExchangePackets.result] at h
  rw [ThresholdGSFlatRelay.tailM,Machine.run_andThenLin,←encodeTuple_cons,h,PMF.pure_bind]
  change (Carry.onFirst _ _).run (MultiTapeTM.frame (encodeTuple [a,s])++encodeTuple [s])=_
  rw [Carry.run_onFirst _ _ _ _ (by simp [GGM.length_encodeTuple',MultiTapeTM.length_frame];omega)]
  rfl

noncomputable def cap (I : Machine) (P : Procs) (T L : ℕ) := I.time+T+L+(P 0).time+(P 1).time+10
noncomputable def tapes (I : Machine) (P : Procs) (B : ℕ) := max I.tapes (max (headM B).tapes
  (max (ThresholdGSFlatRelay.tailM B (P 0)).tapes (ThresholdGSFlatRelay.tailM B (P 1)).tapes))
noncomputable def mc (I : Machine) (P : Procs) (B : ℕ) := HashSignS.padM (tapes I P B)
theorem fitI (I : Machine) (P : Procs) (B : ℕ) : I.tapes≤(mc I P B).tapes := le_max_left ..
theorem fitH (I : Machine) (P : Procs) (B : ℕ) : (headM B).tapes≤(mc I P B).tapes :=
  (le_max_left ..).trans (le_max_right ..)
theorem fitT (I : Machine) (P : Procs) (B : ℕ) (o : Fin 2) :
    (ThresholdGSFlatRelay.tailM B (P o)).tapes≤(mc I P B).tapes := by
  apply le_trans _ ((le_max_right ..).trans (le_max_right ..))
  fin_cases o
  · exact le_max_left ..
  · exact le_max_right ..
noncomputable def space (I : Machine) (P : Procs) (B : ℕ) := 4*nn (carrier B)+4+I.cost+(headM B).cost+
  (ThresholdGSFlatRelay.tailM B (P 0)).cost+(ThresholdGSFlatRelay.tailM B (P 1)).cost

def fetch : Prog 42 := .prim (.copy 1 2)
noncomputable def ports (I : Machine) (P : Procs) (T L : ℕ) : Fin 4 → Relay.FwdRoutine (nT (mc I P (cap I P T L))) 2 :=
  let B := cap I P T L
  let M := mc I P B
  let C := carrier B
  let V := space I P B
  Fin.append (fun o : Fin 2 => ExchangeRoutine.routine C o M (headM B) (ThresholdGSFlatRelay.tailM B (P o))
      (fitH ..) (fitT ..) T L V false)
    ![ThresholdPaddedPort.routine 2 M T B fetch, LocalRoutine.routine C 2 M I (fitI ..) T V true]

noncomputable def respond {τ : Type} (P : Procs) (L : ℕ) (O : Fin 2 × W → StateT τ PMF W) (s : W) (z : Fin 2 × W) (t : τ) :=
  (O z t).bind fun v => ((P z.1).run (encodeTuple [v.1.take L,s])).map (fun w => (w,v.2))
noncomputable def host {τ : Type} (I : Machine) (P : Procs) (L : ℕ) (O : Fin 2 × W → StateT τ PMF W) :
    Fin 4 × W → StateT (W × τ) PMF W := fun (o,q) (s,t) => Fin.append
      (fun i => (respond P L O s (i,q) t).map (fun v => (v.1,s,v.2)))
      ![PMF.pure (s,s,t),(I.run q).map (fun u => ([],u,t))] o

theorem route {τ : Type} (I : Machine) (P : Procs) (T L : ℕ) (O : Fin 2 × W → StateT τ PMF W)
    (o : Fin 4) (q s : W) (hq : q.length≤T) (hs : s.length≤cap I P T L) :
    Relay.FwdRuns O (ports I P T L o) (Inline.layout q [] s)
      (fun t => (host I P L O (o,q) (s,t)).map (fun z => (Inline.layout q z.1 z.2.1,z.2.2))) := by
  let B := cap I P T L
  let C := carrier B
  let M := mc I P B
  let V := space I P B
  have hT : T≤B := by unfold B cap;omega
  have hL : L≤B := by unfold B cap;omega
  have hS : s.length≤B := hs
  have wide : 8*B+8≤nn C := by rw [show nn C=_ from width_eq B];dsimp [B,cap];omega
  have cut : q.take (T+1)=q := List.take_of_length_le (by omega)
  have spaceB : 4*nn C+4≤V := by unfold V space;change _≤_;dsimp [C];omega
  induction o using Fin.addCases (m:=2) (n:=2) with
  | left i =>
    let out := fun (_ : Unit) (a : W) => ((P i).run (encodeTuple [a.take L,s])).map (fun w => (w,s))
    have slim : CommitQuery.limit C L=L := Nat.min_eq_left (by omega)
    have tc : (ThresholdGSFlatRelay.tailM B (P i)).cost≤V := by fin_cases i <;> dsimp [V,space] <;> omega
    have pc : (P i).time≤B := by fin_cases i <;> dsimp [B,cap] <;> omega
    have hx := ThresholdHostedBatch.transaction C O i M (headM B) (ThresholdGSFlatRelay.tailM B (P i))
      (fitH ..) (fitT ..) T L V q s (by omega) (by omega) spaceB
      ((headM B).time_le_cost.trans (by dsimp [V,space];omega)) ((Machine.time_le_cost _).trans tc)
      (by rw [cut];simp [LocalRoutine.input,GGM.length_encodeTuple'];omega)
      (PMF.pure ()) (fun _ => q) (fun _ => encodeTuple [s,s]) out
      (by simp only [cut,LocalRoutine.input,Bool.false_eq_true,ite_false,PMF.pure_map];exact head_run B s q hS (hq.trans hT))
      (by intro _ _;simp [GGM.length_encodeTuple'];omega)
      (by intro _ _ a;simpa [slim,out,PMF.map_comp,Function.comp_def] using
        tail_run B (P i) (a.take L) s ((List.length_take_le ..).trans hL) hS)
      (by intro _ _ a r hr
          obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
          have := MLoop.length_le_time_of_mem_run _ _ _ hv
          simp;omega)
    simpa only [ports,host,Fin.append,Fin.addCases_left,respond,out,PMF.pure_bind,PMF.map_comp,Function.comp_def,PMF.map_bind] using hx
  | right i =>
    fin_cases i
    · have law : fetch.run (ThresholdSetupPacket.table q [] s)=ThresholdSetupPacket.table q s s := by
        funext j;fin_cases j <;> rfl
      change Relay.FwdRuns O (ThresholdPaddedPort.routine 2 M T B fetch) _ (fun t =>
        (PMF.pure (s,s,t)).map (fun z => (Inline.layout q z.1 z.2.1,z.2.2)))
      simpa only [PMF.pure_map] using
        ThresholdPaddedPort.runs O M T B fetch (by trivial) rfl q s s s hq hT hS law
    · have init := LocalRoutine.runs_init C O M I (fitI ..) T V q s (by omega) (by omega) (by omega)
        (I.time_le_cost.trans (by dsimp [V,space];omega))
      simpa only [ports,host,Fin.append,Fin.addCases_right,show (⟨1,by decide⟩ : Fin 2)=1 from rfl,
        Matrix.cons_val_one,Matrix.cons_val_zero,cut,PMF.map_comp,Function.comp_def] using init

end Foundations.ThresholdGSPrivatePorts
