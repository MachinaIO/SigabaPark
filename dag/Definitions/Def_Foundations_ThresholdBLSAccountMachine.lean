import Definitions.Def_Foundations_ThresholdBLSAccountDriver
import Definitions.Def_Foundations_ThresholdBLSAccountPorts

/-! Run the accountable second stage and its terminal hash transaction against the ordinary two-port BLS host. -/
set_option maxRecDepth 8192
namespace Foundations.ThresholdBLSAccountMachine
open SigabaNeo Cslib Turing CSM MRoutine ThresholdBLSAccountPorts
noncomputable def driver (I E : Machine) (A : Machine 2) (N : ℕ) := ThresholdBLSAccountDriver.machine A N I.time E.time
noncomputable def clock (I E : Machine) (T L : ℕ) := ∑ o,(ports I E T L o).time
noncomputable def machine (I E : Machine) (A : Machine 2) (N L : ℕ) :=
  let D := driver I E A N
  let B := limit I E D.time L
  InlineFwd.fwdMachine (m:=42+mTapes (mc I E B)) (ports I E D.time L) D [] (clock I E D.time L) B

theorem end_length {τ : Type} (B L : ℕ) (E : Machine) (O : Fin 2 × W → StateT τ PMF W)
    (q s : W) (t : τ) (y : W × W × τ) (hy : y∈(terminal B L E O q s t).support) :
    y.1.length≤E.time ∧ y.2.1=[] := by
  obtain ⟨m,_,h⟩ := (PMF.mem_support_bind_iff ..).mp hy
  obtain ⟨a,_,h'⟩ := (PMF.mem_support_bind_iff ..).mp h
  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp h'
  exact ⟨MLoop.length_le_time_of_mem_run _ _ _ hv,rfl⟩

noncomputable def capped {τ : Type} (O : Fin 2 × W → StateT τ PMF W) (L : ℕ)
    (z : Fin 2 × W) (t : τ) := (O z t).map fun r => (r.1.take L,r.2)

theorem run {τ : Type} (I E : Machine) (A : Machine 2) (N L : ℕ) (O : Fin 2 × W → StateT τ PMF W)
    (x : W) (hx : x.length=N) (t : τ) :
    let D := driver I E A N
    let B := limit I E D.time L
    (machine I E A N L).runWith O x t=(I.run x).bind fun s =>
      (A.runWith (capped O L) (ThresholdBLSViewPort.result I.time [] s) t).bind fun z =>
        (terminal B L E O z.1 s z.2).map (fun y => (y.1,y.2.2)) := by
  intro D B
  let J := host I E D.time L O
  have fetch (q s : W) (t : τ) : J (3,q) (s,t)=PMF.pure (ThresholdBLSViewPort.result I.time q s,s,t) := rfl
  have init (q s : W) (t : τ) : J (4,q) (s,t)=(I.run q).map (fun v => (([]:W),v,t)) := rfl
  have lenE : E.time≤B := by unfold B limit;omega
  have lenI : I.time≤B := by unfold B limit;omega
  have lenL : L≤B := by unfold B limit;omega
  have h := InlineFwd.runWith_fwdMachine (m:=42+mTapes (mc I E B)) (ports I E D.time L) D []
    (clock I E D.time L) B O id (fun s : W => s.length≤B) J
    (fun o => Finset.single_le_sum (f:=fun j => (ports I E D.time L j).time) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o))
    (fun o q s hq hs => route I E D.time L O o q s hq hs)
    (by
      intro o q s u hq hs z hz
      induction o using Fin.addCases (m:=2) (n:=3) with
      | left i =>
        simp only [J,host,Fin.append,Fin.addCases_left] at hz
        obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        exact ⟨hs,(List.length_take_le ..).trans lenL⟩
      | right i =>
        fin_cases i
        · obtain ⟨l,e⟩ := end_length B L E O q s u z hz
          exact ⟨by simp [e],l.trans lenE⟩
        · change z∈(PMF.pure (ThresholdBLSViewPort.result I.time q s,s,u)).support at hz
          rw [(PMF.mem_support_pure_iff ..).mp hz]
          exact ⟨hs,(ThresholdBLSViewPort.result_length ..).trans lenI⟩
        · change z∈((I.run q).map (fun w => (([]:W),w,u))).support at hz
          obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
          exact ⟨(MLoop.length_le_time_of_mem_run _ _ _ hv).trans lenI,by simp⟩) [] (by simp) rfl x t
  change (machine I E A N L).runWith O x t=(D.runWith J x ([],t)).map _ at h
  rw [h,show D=ThresholdBLSAccountDriver.machine A N I.time E.time from rfl,
    ThresholdBLSAccountDriver.run _ _ _ _ J x hx]
  · simp only [init,fetch,PMF.map_bind,PMF.bind_map,PMF.pure_bind,Function.comp_def]
    apply congrArg (PMF.bind _)
    funext s
    let view := ThresholdBLSViewPort.result I.time [] s
    let F' := fun z : Fin 2 × W => J (z.1.castSucc.castSucc.castSucc,z.2)
    have eq := ProbOracleComp.runWith_map_state (capped O L) F' (fun v => (s,v)) (by
      intro z v
      rcases z with ⟨i,q⟩
      fin_cases i <;> simp [capped,F',J,host,Fin.append,PMF.map_comp,Function.comp_def] <;> rfl)
      (A.machine.runOracle A.time view) t
    change (A.runWith (capped O L) view t).map (fun z => (z.1,s,z.2))=A.runWith F' view (s,t) at eq
    change (A.runWith F' view (s,t)).bind _=_
    rw [←eq,PMF.bind_map]
    rfl
  · intro a ha r hr
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    rw [(PMF.mem_support_pure_iff ..).mp hr]
    exact ThresholdBLSViewPort.result_length ..
  · rintro b ⟨s,u⟩ r hr
    exact (end_length B L E O b s u r hr).1

end Foundations.ThresholdBLSAccountMachine
