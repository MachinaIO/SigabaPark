import Definitions.Def_Foundations_IDNormalizedWrapper
import Definitions.Def_Foundations_ThresholdOracleClock
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
/-! # Recovering the complete chronological registers at adversary termination
The fifth request is issued even if the original adversary consumes its clock.
The public response bound uses only the original clock and transcript budget. -/
namespace Foundations.IDTerminalState
open SigabaNeo Cslib Turing IDHostCircuit IDNormalizedPorts IDSessionKernel IDCheckedRegisters
def cut (L : ℕ) (w : W) := Glue.cut L id [] w
theorem cutFit (L : ℕ) (w : W) : (cut L w).length≤L := by
  unfold cut Glue.cut;split <;> simp_all
noncomputable def driver (A : Machine 4) (L : ℕ) := OutQ.outQuery (ThresholdOracleClock.machine A) L
noncomputable def host {τ : Type} (k : Config) (o : O τ k.h) (g : W → W → W → Prop)
    (ch : Fin 5 × W) (s : IDSessionResume.State k.r k.h × τ) : PMF (W × IDSessionResume.State k.r k.h × τ) :=
  Fin.lastCases (PMF.pure (cut (IDRegisterWidth.cap k.r k.h k.T k.U) (IDResumeRegisters.word s.1),s))
    (fun j => joint o g (j,ch.2) s) ch.1
theorem reachable {τ : Type} (k : Config) (A : Machine 4) (time : A.time≤k.T) (o : O τ k.h)
    (g : W → W → W → Prop) (x : W) (ts : List W) (supply : (encodeTuple ts).length≤k.U) (t : τ)
    (v : W × IDSessionResume.State k.r k.h × τ)
    (hv : v∈(A.runWith (joint o g) x (IDSessionResume.initial k.r k.h ts,t)).support) : IDSessionSpace.Inv k.T k.U v.2.1 := by
  let J := fun q : Fin 4 × W => joint (r:=k.r) o g (q.1,q.2.take k.T)
  have eq : A.runWith (joint o g) x= A.runWith J x := by
    funext st
    unfold Machine.runWith ProbOracleComp.runWith OracleComp.runWith
    apply congrFun
    let coins := fun n => StateT.lift (σ := IDSessionResume.State k.r k.h × τ) (ProbComp.unifOracle n)
    change OracleComp.interpret (OracleComp.sumHandler coins (joint o g)) _ = OracleComp.interpret (OracleComp.sumHandler coins J) _
    apply OracleComp.QueriesSatisfy.interpret_congr (MultiTapePTM.query_bounds_runOracle A.machine A.time x).2
    intro q hq
    cases q with
    | inl _ => rfl
    | inr q => dsimp [J,OracleComp.sumHandler];rw [List.take_of_length_le (hq.trans time)]
  rw [eq] at hv
  apply ProbOracleComp.runWith_invariant J (fun st => IDSessionSpace.Inv k.T k.U st.1) _
    (A.machine.runOracle A.time x) _ (IDSessionSpace.fresh _ _ _ _ _ supply) v.1 v.2 hv
  intro q s inv a s' ha
  exact (IDNormalizedWrapper.bounded k o g q.1 (q.2.take k.T) s.1 s.2 (List.length_take_le ..) inv (a,s') ha).1
theorem run {τ : Type} (k : Config) (A : Machine 4) (time : A.time≤k.T) (o : O τ k.h) (g : W → W → W → Prop)
    (x : W) (ts : List W) (supply : (encodeTuple ts).length≤k.U) (t : τ) :
    (driver A (IDRegisterWidth.cap k.r k.h k.T k.U)).runWith (host k o g) x (IDSessionResume.initial k.r k.h ts,t)=
      (A.runWith (joint o g) x (IDSessionResume.initial k.r k.h ts,t)).map (fun a => (IDResumeRegisters.word a.2.1,a.2)) := by
  let L := IDRegisterWidth.cap k.r k.h k.T k.U
  have ord : (fun q : Fin 4 × W => host k o g (q.1.castSucc,q.2))=joint (r:=k.r) o g := by
    funext q s;simp [host]
  have last (w : W) (s : IDSessionResume.State k.r k.h × τ) :
      host k o g (Fin.last 4,w) s=PMF.pure (cut L (IDResumeRegisters.word s.1),s) := by simp only [host,Fin.lastCases_last,L]
  rw [driver,OutQ.runWith_outQuery _ _ _ _ _ (by rw [ord];apply ThresholdOracleClock.halts) (by
    intro w s a ha;rw [last,PMF.mem_support_pure_iff] at ha;subst a;exact cutFit ..),ord,ThresholdOracleClock.law]
  simp only [last,PMF.bind_pure_comp]
  apply Probability.PMF.map_congr_on_support
  intro v hv
  have := IDRegisterWidth.space k.T k.U _ (reachable k A time o g x ts supply t v hv)
  simp [cut,Glue.cut,L,this]
end Foundations.IDTerminalState
