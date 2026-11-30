import Definitions.Def_Foundations_ThresholdCCASetupRound

/-! # Joint adaptive round law and induction invariant for ordinary CCA forwarding -/
namespace Foundations.ThresholdCCAPorts.Data
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GenericThresholdDecC Threshold GGMHM
open GenericThresholdSig (Word)
open ThresholdCCASession (Session encode)
variable (D : ThresholdCCAPorts.Data)

noncomputable def observable {τ : Type} (q : Word) (z : Word × Session × τ) : Store (EtMR.nT D.Mc) × τ :=
  (Inline.layout q z.1 (encode z.2.1),z.2.2)

def Round {τ : Type} (O : Adaptive.Host τ) (o : Fin 3) (q : Word) (s : Session) : Prop :=
  Relay.FwdRuns O (D.ports ⟨o.val,by omega⟩) (Inline.layout q [] (encode s))
      (fun u => (D.handler O (o,q) (s,u)).map (D.observable q)) ∧
  ∀ u z,z∈(D.handler O (o,q) (s,u)).support → D.Valid z.2.1 ∧ z.1.length≤D.replyWidth

theorem setup_round {τ : Type} (O : Adaptive.Host τ) (f : D.Fits) (q : Word) (s : Session) (v : D.Valid s) (hq : q.length≤D.T) :
    D.Round O ThresholdDec.setupOp q s := by
  obtain ⟨h,w⟩ := D.setup_run O f q s v hq
  constructor
  · change Relay.FwdRuns O (D.ports 0) _ _
    simp only [D.setup_step,PMF.pure_map,observable];exact h
  · intro u z hz;rw [D.setup_step,PMF.mem_support_pure_iff] at hz;subst z;exact ⟨D.setup_state q s v hq,w⟩

theorem idle_round {τ : Type} (O : Adaptive.Host τ) (f : D.Fits) (enc : Bool) (q : Word) (s : Session) (v : D.Valid s)
    (hq : q.length≤D.T)
    (denied : (ThresholdCCARequestGate.active (encode s) && ThresholdCCAAdmission.admitted D.p enc D.T q)=false)
    (idle : ∀ u,D.handler O (if enc then ThresholdDec.encOp else ThresholdDec.decOp,q) (s,u)=PMF.pure ([],s,u)) :
    D.Round O (if enc then ThresholdDec.encOp else ThresholdDec.decOp) q s := by
  have enough := f.enough;unfold allocation at enough
  have sz := (D.state_bound s v).trans (show D.stateWidth≤D.B by omega)
  let HV := ThresholdCCAPortRouting.branch D.Mc D.T D.B (ThresholdCCAVectorGate.code D.T D.p.n (PKE.cost (base D.b D.cipher))) D.decPort
    (ThresholdCCAPortRouting.malformed D.Mc D.p.n D.T D.B)
  let yes := if enc then D.encPort else HV
  have rejected := ThresholdCCAPortRouting.rejection O D.p enc D.Mc D.T D.B D.K yes q (encode s) hq (by omega) sz (by omega) denied
  have run := ThresholdCCABranch.forwards O D.Mc _ _ q (encode s) _ rejected
  constructor
  · have eqn : D.ports ⟨(if enc then ThresholdDec.encOp else ThresholdDec.decOp).val,by omega⟩ =
        ThresholdCCAPortRouting.guarded D.p enc D.Mc D.T D.B D.K yes := by cases enc <;> rfl
    rw [eqn]
    simp only [idle,PMF.pure_map,observable]
    exact run
  · intro u z hz;rw [idle,PMF.mem_support_pure_iff] at hz;subst z;exact ⟨v,Nat.zero_le _⟩

theorem inactive {τ : Type} (O : Adaptive.Host τ) (f : D.Fits) (enc : Bool) (q : Word) (s : Session) (v : D.Valid s)
    (hq : q.length≤D.T) (closed : ThresholdCCARequestGate.active (encode s)=false) :
    D.Round O (if enc then ThresholdDec.encOp else ThresholdDec.decOp) q s := by
  apply D.idle_round O f enc q s v hq (by simp [closed])
  intro u
  obtain ⟨pk,phase,log⟩ := s
  cases phase <;> cases enc <;>
    simp [handler,ThresholdCCASession.step,ThresholdCCASession.cap,ThresholdCCASession.strip,ThresholdCCASession.put,
      ThresholdCCAHistoryProjection.handler,Adaptive.route,encode,ThresholdCCAIngress.live,ThresholdCCARequestGate.active,
      ThresholdDec.setupOp,ThresholdDec.encOp,ThresholdDec.decOp,PMF.pure_map] at *
  all_goals split <;> simp [PMF.pure_map]

theorem enc_malformed {τ : Type} (O : Adaptive.Host τ) (f : D.Fits) (pk q : Word) (L : Finset ℕ) (log : Hybrid.ChallengeLog)
    (v : D.Valid (pk,.active L,log)) (hq : q.length≤D.T)
    (no : ThresholdCCAAdmission.admitted D.p true D.T q=false) : D.Round O ThresholdDec.encOp q (pk,.active L,log) := by
  apply D.idle_round O f true q _ v hq (by simp [no])
  intro u
  have impossible := mt (ThresholdCCARequestGate.encryption D.p D.T q hq).2 (show ThresholdCCAAdmission.admitted D.p true D.T q≠true by simp [no])
  simp only [handler,ThresholdCCASession.step,ThresholdCCASession.cap,ThresholdCCASession.strip,ThresholdCCASession.put,
    ThresholdCCAHistoryProjection.handler,Adaptive.route,ThresholdDec.encOp,ThresholdDec.setupOp,ite_true,show (1:Fin 3)≠0 by decide,ite_false,true_and]
  split
  · simp [PMF.pure_map]
  · split
    · next a b d eqn =>
        have bad : ¬(ThresholdDec.IsMsg D.p a ∧ ThresholdDec.IsMsg D.p b ∧ a.length=b.length ∧ ThresholdDec.IsAD D.p d) :=
          fun z => impossible ⟨a,b,d,eqn,z⟩
        simp [bad,PMF.pure_map]
    · simp [PMF.pure_map]

theorem dec_malformed {τ : Type} (O : Adaptive.Host τ) (f : D.Fits) (pk q : Word) (L : Finset ℕ) (log : Hybrid.ChallengeLog)
    (v : D.Valid (pk,.active L,log)) (hq : q.length≤D.T)
    (no : ThresholdCCAAdmission.admitted D.p false D.T q=false) : D.Round O ThresholdDec.decOp q (pk,.active L,log) := by
  apply D.idle_round O f false q _ v hq (by simp [no])
  intro u
  change D.handler O (ThresholdDec.decOp,q) ((pk,.active L,log),u)=_
  have impossible := mt (ThresholdCCARequestGate.opening D.p D.T q hq).2 (show ThresholdCCAAdmission.admitted D.p false D.T q≠true by simp [no])
  simp only [handler,ThresholdCCASession.step,ThresholdCCASession.cap,ThresholdCCASession.strip,ThresholdCCASession.put,
    ThresholdCCAHistoryProjection.handler,Adaptive.route,ThresholdDec.decOp,ThresholdDec.encOp,ThresholdDec.setupOp,
    show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,false_and,ite_false]
  split
  · next c d eqn =>
      have bad : ¬ThresholdDec.IsAD D.p d := fun z => impossible ⟨c,d,eqn,z⟩
      simp [bad,PMF.pure_map]
  · simp [PMF.pure_map]

end Foundations.ThresholdCCAPorts.Data
