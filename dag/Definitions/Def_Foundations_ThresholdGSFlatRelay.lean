import Definitions.Def_Foundations_ThresholdBatchTransaction
import Definitions.Def_Foundations_ThresholdHostedBatch
import Definitions.Def_Foundations_NonceRouteWorkspace

/-! A single clocked two-port machine for adaptive postprocessing. Every
ordinary host call preserves its complete state; a local tape receives both
the capped ordinary answer and the original query, including malformed ones. -/
namespace Foundations.ThresholdGSFlatRelay
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib CSM MRoutine ElGamalM EtMR NonceRouteWorkspace
abbrev W := List Bool
abbrev Processors := Fin 2 → Machine
noncomputable def headM (B : ℕ) := ThresholdBatchTransaction.prepare (GGMHM.idM B) B
noncomputable def tailM (B : ℕ) (M : Machine) :=
  (ThresholdExchangePackets.machine B .reply).andThenLin (Carry.onFirst M (20*B+10))

theorem tail_run (B : ℕ) (M : Machine) (q a : W) (hq : q.length≤B) (ha : a.length≤B) :
    (tailM B M).run (MultiTapeTM.frame a++encodeTuple [q,[]])=
      (M.run (encodeTuple [a,q])).map fun out => encodeTuple [out,[]] := by
  have h := ThresholdExchangePackets.run_packet B .reply a q [] ha hq (by simp)
  simp only [ThresholdExchangePackets.fields,ThresholdExchangePackets.result] at h
  rw [tailM,Machine.run_andThenLin,←encodeTuple_cons,h,PMF.pure_bind]
  change (Carry.onFirst _ _).run (MultiTapeTM.frame (encodeTuple [a,q])++encodeTuple [[]])=_
  rw [Carry.run_onFirst _ _ _ _ (by simp [GGM.length_encodeTuple',MultiTapeTM.length_frame];omega)]
  rfl

noncomputable def cap (P : Processors) (T L : ℕ) := T+L+(∑ o,(P o).time)+10
theorem procTime (P : Processors) (T L : ℕ) (o : Fin 2) : (P o).time≤cap P T L := by
  have h := Finset.single_le_sum (f:=fun j => (P j).time) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  unfold cap;omega

noncomputable def tapes (P : Processors) (B : ℕ) := max (headM B).tapes (max (tailM B (P 0)).tapes (tailM B (P 1)).tapes)
noncomputable def Mc (P : Processors) (B : ℕ) := HashSignS.padM (tapes P B)
theorem head_fit (P : Processors) (B : ℕ) : (headM B).tapes≤(Mc P B).tapes := Nat.le_max_left .. 
theorem tail_fit (P : Processors) (B : ℕ) (o : Fin 2) : (tailM B (P o)).tapes≤(Mc P B).tapes := by
  change _≤max _ (max _ _);fin_cases o <;> apply le_trans _ (Nat.le_max_right ..)
  · exact Nat.le_max_left ..
  · exact Nat.le_max_right ..
noncomputable def space (P : Processors) (B : ℕ) (o : Fin 2) :=
  4*nn (carrier B)+4+(headM B).cost+(tailM B (P o)).cost
noncomputable def ports (P : Processors) (T L : ℕ) (o : Fin 2) :=
  let B := cap P T L
  ExchangeRoutine.routine (carrier B) o (Mc P B) (headM B) (tailM B (P o)) (head_fit ..) (tail_fit ..)
    T L (space P B o) false
noncomputable def clock (P : Processors) (T L : ℕ) := ∑ o,(ports P T L o).time
noncomputable def machine (P : Processors) (A : Machine 2) (L : ℕ) := InlineFwd.fwdMachine
  (m:=42+mTapes (Mc P (cap P A.time L))) (ports P A.time L) A [] (clock P A.time L) (cap P A.time L)

noncomputable def oracle {τ : Type} (P : Processors) (L : ℕ) (host : Fin 2 × W → StateT τ PMF W)
    (q : Fin 2 × W) (s : τ) := (host q s).bind fun a =>
      ((P q.1).run (encodeTuple [a.1.take L,q.2])).map fun r => (r,a.2)

theorem transaction {τ : Type} (P : Processors) (T L : ℕ) (host : Fin 2 × W → StateT τ PMF W)
    (o : Fin 2) (q : W) (hq : q.length≤T) :
    Relay.FwdRuns host (ports P T L o) (Inline.layout q [] []) (fun s =>
      (oracle P L host (o,q) s).map fun z => (Inline.layout q z.1 [],z.2)) := by
  let B := cap P T L
  let C := carrier B
  have bT : T≤B := by unfold B cap;omega
  have bL : L≤B := by unfold B cap;omega
  have wide : 6*B+5≤nn C := by rw [show nn C=nn (carrier 0)+4096*B from width_eq B];unfold B cap;omega
  have pw := ThresholdBatchTransaction.prepare_run (GGMHM.idM B) B [] q (by simp) (hq.trans bT)
    (by intro w hw;rw [GGMHM.run_idM _ _ (hq.trans bT)] at hw;simpa [(PMF.mem_support_pure_iff ..).mp hw] using hq.trans bT)
  let out := fun (_ : Unit) (a : W) => ((P o).run (encodeTuple [a.take L,q])).map (fun w => (w,([]:W)))
  have lim : CommitQuery.limit C L=L := Nat.min_eq_left (by omega)
  have hx := ThresholdHostedBatch.transaction C host o (Mc P B) (headM B) (tailM B (P o))
    (head_fit ..) (tail_fit ..) T L (space P B o) q [] (by omega) (by simp)
    (by dsimp [space,C];omega) (by unfold space;have := Machine.time_le_cost (headM B);omega)
    (by unfold space;have := Machine.time_le_cost (tailM B (P o));omega)
    (by simp [LocalRoutine.input,space,GGM.length_encodeTuple',List.take_of_length_le (by omega : q.length≤T+1)];change _≤_;dsimp [C] at wide;omega)
    (PMF.pure ()) (fun _ => q) (fun _ => encodeTuple [q,[]]) out
    (by simpa [headM,LocalRoutine.input,List.take_of_length_le (by omega : q.length≤T+1),GGMHM.run_idM B q (hq.trans bT)] using pw)
    (by intro _ _;simp [GGM.length_encodeTuple'];omega)
    (by intro _ _ a;simpa [lim,out,PMF.map_comp,Function.comp_def] using tail_run B (P o) q (a.take L) (hq.trans bT) ((List.length_take_le ..).trans bL))
    (by intro _ _ a r hr
        obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        have len := MLoop.length_le_time_of_mem_run _ _ _ hw
        have bound : (P o).time≤B := procTime ..
        simp;omega)
  simpa only [ports,oracle,out,PMF.pure_bind,PMF.map_bind,PMF.map_comp,Function.comp_def] using hx

theorem run {τ : Type} (P : Processors) (A : Machine 2) (L : ℕ) (host : Fin 2 × W → StateT τ PMF W)
    (x : W) (s : τ) : (machine P A L).runWith host x s=A.runWith (oracle P L host) x s := by
  let O := oracle P L host
  let O' := fun q (t : Unit × τ) => (O q t.2).map fun z => (z.1,(),z.2)
  have h := InlineFwd.runWith_fwdMachine (m:=42+mTapes (Mc P (cap P A.time L))) (ports P A.time L) A []
    (clock P A.time L) (cap P A.time L) host (fun _ : Unit => ([]:W)) (fun _ => True) O'
    (fun o => Finset.single_le_sum (f:=fun j => (ports P A.time L j).time) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o))
    (by intro o q _ hq _;simpa [O',O,PMF.map_comp,Function.comp_def] using transaction P A.time L host o q hq)
    (by intro o q _ t _ _ r hr
        obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        obtain ⟨a,_,ha⟩ := (PMF.mem_support_bind_iff ..).mp hz
        obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
        have sz := MLoop.length_le_time_of_mem_run _ _ _ hw
        constructor
        · trivial
        · exact sz.trans (procTime ..)) () trivial rfl x s
  refine h.trans ?_
  apply ProbOracleComp.runWith_map_state O' O Prod.snd _ _ ((),s)
  intro q t;simp only [O',PMF.map_comp,Function.comp_def];exact PMF.map_id _

end Foundations.ThresholdGSFlatRelay
