import Definitions.Def_Foundations_ThresholdSignatureClock
import Definitions.Def_Foundations_ThresholdForwardMachine

/-! # Running the assembled threshold signature simulator on one ordinary oracle -/
namespace Foundations.ThresholdSignaturePorts.Data
open SigabaNeo Cslib Turing EtMR MRoutine GenericThresholdSig ThresholdSignatureSession
open GenericThresholdSig.IndexScan (indices)
variable (D : Data)

structure Fits : Prop where
  time : D.T≤D.B
  positive : 1≤D.B
  output : D.outputTime+1≤D.B
  state : 2*D.pkBound+2*D.T+3≤D.B
  signer : Signature.cost D.signer≤D.B
  order : indices D.p.n=D.left++(D.j.val+1)::D.right
  left : D.j.val+1∉D.left
  right : D.j.val+1∉D.right
  keys : ∀ i ∈ indices D.p.n,(D.key i).length≤Signature.cost D.signer
  vector : D.p.n*(2*Signature.cost D.signer+1)≤D.B
  jobs : ∀ f ∈ ThresholdSigningJobs.prefixes (Signature.paramsWord D.b) D.aux,f.length≤D.B

noncomputable def clocks := ∑ o,(D.ports o).time
def answer := 2*(D.outputTime+1)+2*Signature.cost D.signer+2
def reply := 6*D.B+3+D.p.n*(2*D.B+1)+D.answer

noncomputable def init {τ : Type} (q : Word) (s : Session × τ) := PMF.pure (D.initial q,s.2)
noncomputable def finish {τ : Type} (q : Word) (s : Session × τ) := PMF.pure (D.submit q,s)
noncomputable def handler {τ : Type} (O : Fin 1 × Word → StateT τ PMF Word) :=
  step D.p D.b D.signer D.j D.shares O
noncomputable def oracle {τ : Type} (O : Fin 1 × Word → StateT τ PMF Word) :=
  ThresholdOracleDriver.oracle D.init (D.handler O) D.finish

private theorem at0 {τ : Type} (O : Fin 1 × Word → StateT τ PMF Word) (q : Word) :
    D.oracle O (0,q)=D.handler O (0,q) := rfl
private theorem at1 {τ : Type} (O : Fin 1 × Word → StateT τ PMF Word) (q : Word) :
    D.oracle O (1,q)=D.handler O (1,q) := rfl
private theorem at2 {τ : Type} (O : Fin 1 × Word → StateT τ PMF Word) (q : Word) :
    D.oracle O (2,q)=D.finish q := rfl
private theorem at3 {τ : Type} (O : Fin 1 × Word → StateT τ PMF Word) (q : Word) (s : Session × τ) :
    D.oracle O (3,q) s=PMF.pure ([],D.initial q,s.2) := PMF.pure_map ..

theorem small_submit (q : Word) : (D.submit q).length≤D.answer :=
  (ThresholdSignatureOutput.submission_width _ _ _ _).trans (by unfold answer;have := List.length_take_le (D.outputTime+1) q;omega)

theorem realize {τ : Type} (O : Fin 1 × Word → StateT τ PMF Word) (f : D.Fits)
    (ho : ∀ q u y,y∈(O (0,q) u).support → y.1.length≤D.B)
    (o : Fin 4) (q : Word) (s : Session) (hq : q.length≤D.T) (hs : D.Valid s) :
    Relay.FwdRuns O (D.ports o) (Inline.layout q [] (enc s)) (fun u =>
      (D.oracle O (o,q) (s,u)).map (fun r => (Inline.layout q r.1 (enc r.2.1),r.2.2))) := by
  have sz := D.state_bound s hs f.state
  fin_cases o
  · simpa [at0,at1,at2,at3,handler,step,ThresholdSig.setupOp,PMF.pure_map] using
      D.setup_law O q s hq f.time sz f.keys f.vector
  · have il : (D.left++D.right).length≤D.p.n := by
      have e := congrArg List.length f.order
      simp [indices] at e ⊢;omega
    have h := D.sign_law O q s hq f.time sz f.positive f.left f.right f.jobs
      ((Nat.mul_le_mul_right _ il).trans f.vector) (ho q)
    cases hit : ThresholdSigningGate.allowed D.p.msgLens q (enc s) <;>
      simpa [at0,at1,at2,at3,handler,step,ThresholdSig.setupOp,←f.order,
        indices,key,hit,PMF.pure_map,PMF.map_comp,Function.comp_def] using h
  · simpa [at0,at1,at2,at3,finish,PMF.pure_map] using D.submit_law O q s f.output sz
  · simpa [at0,at1,at2,at3,init,PMF.pure_map] using D.init_law O q s hq f.time sz

theorem stable {τ : Type} (O : Fin 1 × Word → StateT τ PMF Word) (f : D.Fits)
    (ho : ∀ q u y,y∈(O (0,q) u).support → y.1.length≤D.B)
    (o : Fin 4) (q : Word) (s : Session) (u : τ) (hq : q.length≤D.T) (hs : D.Valid s)
    (r : Word × Session × τ) (hr : r∈(D.oracle O (o,q) (s,u)).support) :
    D.Valid r.2.1 ∧ r.1.length≤D.reply := by
  fin_cases o
  · change r ∈ (D.oracle O (0,q) (s,u)).support at hr
    simp only [at0,handler,step,ThresholdSig.setupOp,ite_true,PMF.mem_support_pure_iff] at hr
    subst r
    exact ⟨D.setup_preserves q s hq hs,(D.setup_width q s hs (by have := f.state;omega) f.keys f.vector).trans
      (by unfold reply;omega)⟩
  · change r ∈ (D.oracle O (1,q) (s,u)).support at hr
    by_cases hit : ThresholdSigningGate.allowed D.p.msgLens q (enc s)=true
    · simp only [at1,handler,step,ThresholdSig.setupOp,show (1:Fin 2)≠0 by decide,ite_false,hit,ite_true,Bool.false_eq_true,PMF.mem_support_pure_iff] at hr
      obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact ⟨hs,(D.exchange_width O q u f.signer (ho q u) z hz).trans (by unfold reply;omega)⟩
    · simp only [at1,handler,step,ThresholdSig.setupOp,show (1:Fin 2)≠0 by decide,ite_false,hit,ite_true,Bool.false_eq_true,PMF.mem_support_pure_iff] at hr
      subst r;exact ⟨hs,by simp⟩
  · change r ∈ (D.oracle O (2,q) (s,u)).support at hr
    simp only [at2,finish,PMF.mem_support_pure_iff] at hr;subst r
    exact ⟨hs,(D.small_submit q).trans (by unfold reply;omega)⟩
  · change r ∈ (D.oracle O (3,q) (s,u)).support at hr
    simp only [at3,PMF.mem_support_pure_iff] at hr;subst r
    exact ⟨⟨ThresholdSessionInit.width ..,trivial⟩,by simp⟩

noncomputable def machine (A : Machine 2) (V : ℕ) : Machine 1 :=
  ThresholdForwardMachine.machine D.ports A (ThresholdSig.paramsWord D.p) V D.answer D.clocks D.reply

theorem run {τ : Type} (O : Fin 1 × Word → StateT τ PMF Word) (A : Machine 2) (V : ℕ)
    (f : D.Fits) (ht : (ThresholdOracleDriver.driver A (ThresholdSig.paramsWord D.p) V D.answer).time≤D.T)
    (ho : ∀ q u y,y∈(O (0,q) u).support → y.1.length≤D.B) (x : Word) (hx : x.length≤V) (u : τ) :
    (D.machine A V).runWith O x u =
      (A.runWith (GenericThresholdSig.Adaptive.handler D.p D.b D.signer D.j (D.pk x) D.shares O)
        (ThresholdSig.paramsWord D.p) (.fresh,u)).map (fun r => (D.submit r.1,r.2.2)) := by
  have main := ThresholdForwardMachine.run D.ports A (ThresholdSig.paramsWord D.p) V D.answer D.clocks D.reply O enc
    D.Valid D.init (D.handler O) D.finish
    (by intro q s r hr;rw [finish,PMF.mem_support_pure_iff] at hr;subst r;exact D.small_submit q)
    (fun o => Finset.single_le_sum (fun i _ => Nat.zero_le (D.ports i).time) (Finset.mem_univ o))
    (fun o q s hq => D.realize O f ho o q s (hq.trans ht))
    (fun o q s u hq => D.stable O f ho o q s u (hq.trans ht))
    (([],.stopped) : Session) ⟨Nat.zero_le _,trivial⟩ rfl x hx u
  rw [machine,main,←ThresholdSignatureSession.run D.p D.b D.signer D.j A (D.pk x) D.shares O u]
  simp [init,initial,handler,finish,PMF.pure_bind,PMF.map_comp,PMF.bind_pure_comp,Function.comp_def,project,PMF.map_bind]
  exact PMF.bind_pure_comp ..

end Foundations.ThresholdSignaturePorts.Data
