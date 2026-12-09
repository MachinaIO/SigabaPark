import Definitions.Def_Foundations_ThresholdGSFlatRelay

/-! A one-host adapter runs a private closed machine on each query and its actual reply. -/
namespace Foundations.ParallelReplyRelay
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib CSM MRoutine ElGamalM EtMR NonceRouteWorkspace
open ThresholdGSFlatRelay (W headM tailM head_fit tail_fit Mc space cap procTime tail_run)
noncomputable def ports (P : Machine) (T L : ℕ) (o : Fin 1) :=
  let B := cap (fun _ => P) T L
  ExchangeRoutine.routine (carrier B) o (Mc (fun _ => P) B) (headM B) (tailM B P) (head_fit (fun _ => P) _) (tail_fit (fun _ => P) _ 0)
    T L (space (fun _ => P) B 0) false
noncomputable def clock (P : Machine) (T L : ℕ) := ∑ o,(ports P T L o).time
noncomputable def machine (P : Machine) (A : Machine 1) (L : ℕ) := InlineFwd.fwdMachine
  (m:=42+mTapes (Mc (fun _ => P) (cap (fun _ => P) A.time L))) (ports P A.time L) A [] (clock P A.time L) (cap (fun _ => P) A.time L)

noncomputable def oracle {τ : Type} (P : Machine) (L : ℕ) (host : Fin 1 × W → StateT τ PMF W)
    (q : Fin 1 × W) (s : τ) := (host q s).bind fun a =>
      ((P).run (encodeTuple [a.1.take L,q.2])).map fun r => (r,a.2)

theorem transaction {τ : Type} (P : Machine) (T L : ℕ) (host : Fin 1 × W → StateT τ PMF W)
    (o : Fin 1) (q : W) (hq : q.length≤T) :
    Relay.FwdRuns host (ports P T L o) (Inline.layout q [] []) (fun s =>
      (oracle P L host (o,q) s).map fun z => (Inline.layout q z.1 [],z.2)) := by
  let B := cap (fun _ => P) T L
  let C := carrier B
  have bT : T≤B := by unfold B cap;omega
  have bL : L≤B := by unfold B cap;omega
  have wide : 6*B+5≤nn C := by rw [show nn C=nn (carrier 0)+4096*B from width_eq B];unfold B cap;omega
  have pw := ThresholdBatchTransaction.prepare_run (GGMHM.idM B) B [] q (by simp) (hq.trans bT)
    (by intro w hw;rw [GGMHM.run_idM _ _ (hq.trans bT)] at hw;simpa [(PMF.mem_support_pure_iff ..).mp hw] using hq.trans bT)
  let out := fun (_ : Unit) (a : W) => (P.run (encodeTuple [a.take L,q])).map (fun w => (w,([]:W)))
  have lim : CommitQuery.limit C L=L := Nat.min_eq_left (by omega)
  have hx := ThresholdHostedBatch.transaction C host o (Mc (fun _ => P) B) (headM B) (tailM B P)
    (head_fit (fun _ => P) _) (tail_fit (fun _ => P) _ 0) T L (space (fun _ => P) B 0) q [] (by omega) (by simp)
    (by dsimp [space,C];omega) (by unfold space;have := Machine.time_le_cost (headM B);omega)
    (by dsimp only [space];have := Machine.time_le_cost (tailM B P);omega)
    (by simp [LocalRoutine.input,space,GGM.length_encodeTuple',List.take_of_length_le (by omega : q.length≤T+1)];change _≤_;dsimp [C] at wide;omega)
    (PMF.pure ()) (fun _ => q) (fun _ => encodeTuple [q,[]]) out
    (by simpa [headM,LocalRoutine.input,List.take_of_length_le (by omega : q.length≤T+1),GGMHM.run_idM B q (hq.trans bT)] using pw)
    (by intro _ _;simp [GGM.length_encodeTuple'];omega)
    (by intro _ _ a;simpa [lim,out,PMF.map_comp,Function.comp_def] using tail_run B P q (a.take L) (hq.trans bT) ((List.length_take_le ..).trans bL))
    (by intro _ _ a r hr
        obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        have len := MLoop.length_le_time_of_mem_run _ _ _ hw
        have bound : P.time≤B := procTime (fun _ => P) _ _ 0
        simp;omega)
  simpa only [ports,oracle,out,PMF.pure_bind,PMF.map_bind,PMF.map_comp,Function.comp_def] using hx

theorem run {τ : Type} (P : Machine) (A : Machine 1) (L : ℕ) (host : Fin 1 × W → StateT τ PMF W)
    (x : W) (s : τ) : (machine P A L).runWith host x s=A.runWith (oracle P L host) x s := by
  let O := oracle P L host
  let O' := fun q (t : Unit × τ) => (O q t.2).map fun z => (z.1,(),z.2)
  have h := InlineFwd.runWith_fwdMachine (m:=42+mTapes (Mc (fun _ => P) (cap (fun _ => P) A.time L))) (ports P A.time L) A []
    (clock P A.time L) (cap (fun _ => P) A.time L) host (fun _ : Unit => ([]:W)) (fun _ => True) O'
    (fun o => Finset.single_le_sum (f:=fun j => (ports P A.time L j).time) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o))
    (by intro o q _ hq _;simpa [O',O,PMF.map_comp,Function.comp_def] using transaction P A.time L host o q hq)
    (by intro o q _ t _ _ r hr
        obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        obtain ⟨a,_,ha⟩ := (PMF.mem_support_bind_iff ..).mp hz
        obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
        have sz := MLoop.length_le_time_of_mem_run _ _ _ hw
        constructor
        · trivial
        · exact sz.trans (procTime (fun _ => P) _ _ 0)) () trivial rfl x s
  refine h.trans ?_
  apply ProbOracleComp.runWith_map_state O' O Prod.snd _ _ ((),s)
  intro q t;simp only [O',PMF.map_comp,Function.comp_def];exact PMF.map_id _

noncomputable def factor (P : Machine) (T L : ℕ) :=
  InlineFwd.fwdFactor0 (ports P T L) (clock P T L) (cap (fun _ => P) T L) 0*InlineFwd.wsFactor 0

theorem cost (P : Machine) (A : Machine 1) (L : ℕ) :
    (machine P A L).cost ≤ InlineFwd.fwdFactor0 (ports P A.time L) (clock P A.time L)
      (cap (fun _ => P) A.time L) 0*InlineFwd.wsFactor 0*A.cost := InlineFwd.cost_fwdMachine_le ..
end Foundations.ParallelReplyRelay
