import Definitions.Def_Foundations_ThresholdBLSPrivatePorts

/-! Initialization projects the selected public view before launching the adversary. -/
namespace Foundations.ThresholdBLSPrivateMachine
open SigabaNeo Cslib Turing CSM MRoutine ThresholdBLSPrivatePorts
open ThresholdGSPrivatePorts (W Procs mc cap respond)
noncomputable def driver (I : Machine) (A : Machine 2) (N : ℕ) := ThresholdAdaptiveMachine.driver A N I.time
noncomputable def clock (I : Machine) (P : Procs) (T L : ℕ) := ∑ o,(ports I P T L o).time
noncomputable def machine (I : Machine) (P : Procs) (A : Machine 2) (N L : ℕ) :=
  let D := driver I A N
  let B := cap I P D.time L
  InlineFwd.fwdMachine (m:=42+mTapes (mc I P B)) (ports I P D.time L) D [] (clock I P D.time L) B

theorem run {τ : Type} (I : Machine) (P : Procs) (A : Machine 2) (N L : ℕ) (O : Fin 2 × W → StateT τ PMF W)
    (x : W) (hx : x.length=N) (t : τ) : (machine I P A N L).runWith O x t=
      (I.run x).bind fun s => A.runWith (respond P L O s) (ThresholdBLSViewPort.result I.time [] s) t := by
  let D := driver I A N
  let B := cap I P D.time L
  let J := host I P L O
  have at2 (q s : W) (u : τ) : J (2,q) (s,u)=PMF.pure (ThresholdBLSViewPort.result I.time q s,s,u) := rfl
  have at3 (q s : W) (u : τ) : J (3,q) (s,u)=(I.run q).map (fun v => (([]:W),v,u)) := rfl
  have h := InlineFwd.runWith_fwdMachine (m:=42+mTapes (mc I P B)) (ports I P D.time L) D []
    (clock I P D.time L) B O id (fun s : W => s.length≤B) J
    (fun o => Finset.single_le_sum (f:=fun j => (ports I P D.time L j).time) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o))
    (fun o q s hq hs => route I P D.time L O o q s hq hs)
    (by
      intro o q s u hq hs z hz
      induction o using Fin.addCases (m:=2) (n:=2) with
      | left i =>
        simp only [J,host,Fin.append,Fin.addCases_left] at hz
        obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        unfold respond at hv
        obtain ⟨a,_,hw⟩ := (PMF.mem_support_bind_iff ..).mp hv
        obtain ⟨w,hvlen,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
        have bound : (P i).time≤B := by fin_cases i <;> dsimp [B,cap] <;> omega
        exact ⟨hs,(MLoop.length_le_time_of_mem_run (P i) _ w hvlen).trans bound⟩
      | right i =>
        fin_cases i
        · change z∈(PMF.pure (ThresholdBLSViewPort.result I.time q s,s,u)).support at hz
          rw [(PMF.mem_support_pure_iff ..).mp hz]
          exact ⟨hs,(ThresholdBLSViewPort.result_length ..).trans (by dsimp [B,cap];omega)⟩
        · change z∈((I.run q).map (fun w => (([]:W),w,u))).support at hz
          obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
          refine ⟨(MLoop.length_le_time_of_mem_run _ _ _ hw).trans ?_,by simp⟩
          dsimp [B,cap];omega) [] (by simp) rfl x t
  change (machine I P A N L).runWith O x t=((driver I A N).runWith J x ([],t)).map _ at h
  rw [h,driver,ThresholdAdaptiveMachine.driver_law _ _ _ _ _ hx]
  · simp only [at3,at2,PMF.map_bind,
      PMF.bind_map,PMF.pure_bind,Function.comp_def]
    apply congrArg (PMF.bind _)
    funext s
    let F := respond P L O s
    let F' := fun z : Fin 2 × W => J (z.1.castSucc.castSucc,z.2)
    have eq := ProbOracleComp.runWith_map_state F F' (fun v => (s,v)) (by
      intro z v
      change (F z v).map _=_
      rcases z with ⟨i,c⟩
      fin_cases i <;> rfl) (A.machine.runOracle A.time (ThresholdBLSViewPort.result I.time [] s)) t
    change ((ProbOracleComp.runWith F' _ (s,t)).map _)=_
    rw [←eq,PMF.map_comp]
    exact PMF.map_id _
  · intro a ha r hr
    change a∈((I.run x).map (fun z => ([],z,t))).support at ha
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    change r∈(PMF.pure (ThresholdBLSViewPort.result I.time [] v,v,t)).support at hr
    rw [(PMF.mem_support_pure_iff ..).mp hr]
    exact ThresholdBLSViewPort.result_length ..

end Foundations.ThresholdBLSPrivateMachine
