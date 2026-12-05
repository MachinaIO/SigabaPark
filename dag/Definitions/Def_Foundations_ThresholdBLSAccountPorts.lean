import Definitions.Def_Foundations_ThresholdBLSAccountForward
import Definitions.Def_Foundations_ThresholdBLSAccountFinish
import Definitions.Def_Foundations_ThresholdBLSViewPort

/-! Physical signing, hashing, final extraction, public fetch and installation ports for accountable BLS. -/
set_option maxRecDepth 4096
namespace Foundations.ThresholdBLSAccountPorts
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing CSM MRoutine EtMR NonceRouteWorkspace
open ThresholdBLSAccountWires (message)
open ThresholdBLSAccountFinish (head head_run)
abbrev W := List Bool
def limit (I E : Machine) (T L : ℕ) := I.time+E.time+T+L+10
def inputCap (B : ℕ) := 4*B+2
def contextCap (B : ℕ) := 4*B+2
noncomputable def pre (B : ℕ) := (head (inputCap B)).M
noncomputable def post (B : ℕ) (E : Machine) := ThresholdGSFlatRelay.tailM (contextCap B) E
noncomputable def mc (I E : Machine) (B : ℕ) :=
  HashSignS.padM (max I.tapes (max (pre B).tapes (post B E).tapes))
theorem fitI (I E : Machine) (B : ℕ) : I.tapes≤(mc I E B).tapes := Nat.le_max_left ..
theorem fitH (I E : Machine) (B : ℕ) : (pre B).tapes≤(mc I E B).tapes :=
  (Nat.le_max_left ..).trans (Nat.le_max_right ..)
theorem fitT (I E : Machine) (B : ℕ) : (post B E).tapes≤(mc I E B).tapes :=
  (Nat.le_max_right ..).trans (Nat.le_max_right ..)
noncomputable def width (B : ℕ) := B+(message (inputCap B)).M.time+1
noncomputable def space (I E : Machine) (B : ℕ) :=
  4*nn (carrier (width B))+4+I.cost+(pre B).cost+(post B E).cost

noncomputable def ports (I E : Machine) (T L : ℕ) :=
  let B := limit I E T L
  let C := carrier (width B)
  let M := mc I E B
  let V := space I E B
  Fin.append (fun o : Fin 2 => ThresholdBLSAccountForward.routine o M T L B)
    ![ExchangeRoutine.routine C (1:Fin 2) M (pre B) (post B E) (fitH ..) (fitT ..) T L V false,
      ThresholdPaddedPort.routine 2 M T B (ThresholdBLSViewPort.program I.time),
      LocalRoutine.routine C 2 M I (fitI ..) T V true]

noncomputable def terminal {τ : Type} (B L : ℕ) (E : Machine) (O : Fin 2 × W → StateT τ PMF W)
    (q s : W) (t : τ) :=
  ((message (inputCap B)).M.run q).bind fun m => (O (1,m) t).bind fun z =>
    (E.run (encodeTuple [z.1.take L,encodeTuple [q,s]])).map fun out => (out,([]:W),z.2)

noncomputable def host {τ : Type} (I E : Machine) (T L : ℕ) (O : Fin 2 × W → StateT τ PMF W) :
    Fin 5 × W → StateT (W × τ) PMF W := fun (o,q) (s,t) => Fin.append
      (fun i => (O (i,q) t).map fun z => (z.1.take L,s,z.2))
      ![terminal (limit I E T L) L E O q s t,PMF.pure (ThresholdBLSViewPort.result I.time q s,s,t),
        (I.run q).map (fun v => ([],v,t))] o

theorem route {τ : Type} (I E : Machine) (T L : ℕ) (O : Fin 2 × W → StateT τ PMF W)
    (o : Fin 5) (q s : W) (hq : q.length≤T) (hs : s.length≤limit I E T L) :
    Relay.FwdRuns O (ports I E T L o) (Inline.layout q [] s)
      (fun t => (host I E T L O (o,q) (s,t)).map (fun z => (Inline.layout q z.1 z.2.1,z.2.2))) := by
  let B := limit I E T L
  let C := carrier (width B)
  let M := mc I E B
  let V := space I E B
  have hT : T≤B := by unfold B limit;omega
  have hL : L≤B := by unfold B limit;omega
  have hS : s.length≤B := hs
  have cap : (encodeTuple [s,q]).length ≤ inputCap B := by simp [inputCap,GGM.length_encodeTuple'];omega
  let ctx := encodeTuple [q,s]
  have ctxL : ctx.length≤contextCap B := by simp [ctx,contextCap,GGM.length_encodeTuple'];omega
  have w : 16*B+16+(message (inputCap B)).M.time≤nn C := by rw [show nn C=_ from width_eq (width B)];dsimp [width,B,limit];omega
  have Vc : 4*nn C+4≤V := by unfold V space;dsimp [C];omega
  have cut : q.take (T+1)=q := List.take_of_length_le (by omega)
  induction o using Fin.addCases (m:=2) (n:=3) with
  | left i =>
    simpa only [ports,host,Fin.append,Fin.addCases_left,PMF.map_comp,Function.comp_def] using
      ThresholdBLSAccountForward.runs O i M T L B q s hq hS
  | right i =>
    fin_cases i
    · change Relay.FwdRuns O (ExchangeRoutine.routine C (1:Fin 2) M (pre B) (post B E) (fitH ..) (fitT ..) T L V false) _ (fun t => (terminal B L E O q s t).map _)
      let out := fun (_ : W) (a : W) => (E.run (encodeTuple [a.take L,ctx])).map (fun v => (v,([]:W)))
      have tx := ThresholdHostedBatch.transaction C O (1:Fin 2) M (pre B) (post B E)
        (fitH ..) (fitT ..) T L V q s (by omega) (by omega) Vc
        ((pre B).time_le_cost.trans (by dsimp [V,space];omega))
        ((post B E).time_le_cost.trans (by dsimp [V,space];omega))
        (by rw [cut];simp [LocalRoutine.input,GGM.length_encodeTuple'];omega)
        ((message (inputCap B)).M.run q) id (fun _ => encodeTuple [ctx,[]]) out
        (by simpa only [cut,LocalRoutine.input,Bool.false_eq_true,ite_false,pre,ctx,id_eq] using head_run (inputCap B) s q cap)
        (by intro m hm;have := MLoop.length_le_time_of_mem_run _ _ _ hm
            simp [GGM.length_encodeTuple',contextCap] at *;omega)
        (by intro m hm a
            have lim : CommitQuery.limit C L=L := Nat.min_eq_left (by omega)
            simpa [out,lim,post,PMF.map_comp,Function.comp_def] using ThresholdGSFlatRelay.tail_run
              (contextCap B) E ctx (a.take L) ctxL ((List.length_take_le ..).trans (by unfold contextCap;omega)))
        (by intro m hm a r hr
            obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
            have hz' := MLoop.length_le_time_of_mem_run _ _ _ hz
            have e : E.time≤B := by dsimp [B,limit];omega
            simp;omega)
      simpa only [ports,host,Fin.append,Fin.addCases_right,Matrix.cons_val_zero,terminal,out,PMF.map_bind,
        PMF.map_comp,Function.comp_def,id_eq] using tx
    · have r := ThresholdPaddedPort.runs O M T B (ThresholdBLSViewPort.program I.time)
        (ThresholdBLSViewPort.flags ..).1 (ThresholdBLSViewPort.flags ..).2 q s _ s hq hT hS
        (ThresholdBLSViewPort.law I.time q s)
      change Relay.FwdRuns O (ThresholdPaddedPort.routine 2 M T B (ThresholdBLSViewPort.program I.time)) _ (fun t => (PMF.pure (_,s,t)).map _)
      simpa only [PMF.pure_map] using r
    · change Relay.FwdRuns O (LocalRoutine.routine C 2 M I (fitI ..) T V true) _ (fun t => ((I.run q).map (fun v => (([]:W),v,t))).map _)
      have r := LocalRoutine.runs_init C O M I (fitI ..) T V q s (by omega) (by omega) (by omega)
        (I.time_le_cost.trans (by dsimp [V,space];omega))
      simpa only [ports,host,Fin.append,Fin.addCases_right,Matrix.cons_val_two,Matrix.cons_val_one,
        Matrix.cons_val_zero,cut,PMF.map_comp,Function.comp_def] using r

end Foundations.ThresholdBLSAccountPorts
