import Definitions.Def_Foundations_ThresholdCCAStateBounds

/-! # Adaptive setup round on the five-port CCA driver -/
namespace Foundations.ThresholdCCAPorts.Data
open SigabaNeo SigabaNeo.Tape.Prog Cslib GenericThresholdDecC Threshold GGMHM
open GenericThresholdSig (Word)
open ThresholdCCASession (Session encode)
variable (D : ThresholdCCAPorts.Data)

noncomputable def handler {τ : Type} (O : Adaptive.Host τ) := ThresholdCCASession.step D.p D.b D.sharing D.cipher D.K D.k D.j D.ids
  (GenericThresholdSig.SecurityTrace.hidden D.j D.secret) D.outer O

open Classical in
noncomputable def setup (q : Word) (s : Session) : Word × Session :=
  match s.2.1,decodeSet q with
  | .fresh,some L =>
    if IsIndexSet D.p.n (D.p.t-1) L then
      if D.j.val+1∈L then ([],s.1,.aborted,s.2.2)
      else (encodeTuple [s.1,s.1,encodeTuple (sharesAt D.p.n D.ids L)],s.1,.active L,s.2.2)
    else ([],s)
  | _,_ => ([],s)

theorem setup_step {τ : Type} (O : Adaptive.Host τ) (q : Word) (s : Session) (u : τ) :
    D.handler O (ThresholdDec.setupOp,q) (s,u)=PMF.pure ((D.setup q s).1,(D.setup q s).2,u) := by
  classical
  obtain ⟨pk,phase,log⟩ := s
  cases phase <;> cases h : decodeSet q <;>
    simp [handler,ThresholdCCASession.step,ThresholdCCASession.cap,ThresholdCCASession.strip,ThresholdCCASession.put,
      ThresholdCCAHistoryProjection.handler,Adaptive.route,setup,ThresholdDec.encOp,ThresholdDec.setupOp,h,PMF.pure_map]
  rename_i L
  by_cases auth : IsIndexSet D.p.n (D.p.t-1) L <;> by_cases bad : D.j.val+1∈L <;> simp [auth,bad,PMF.pure_map]

theorem setup_state (q : Word) (s : Session) (v : D.Valid s) (hq : q.length≤D.T) : D.Valid (D.setup q s).2 := by
  classical
  obtain ⟨pk,phase,log⟩ := s
  cases phase with
  | aborted | active => simpa only [setup] using v
  | fresh =>
    cases d : decodeSet q with
    | none => simpa only [setup,d] using v
    | some L =>
      by_cases ok : IsIndexSet D.p.n (D.p.t-1) L
      · by_cases hit : D.j.val+1∈L
        · simp only [setup,d,if_pos ok,if_pos hit]
          exact ⟨v.canonical,v.publicBound,v.count,v.entries,v.phase⟩
        · simp only [setup,d,if_pos ok,if_neg hit]
          exact ⟨v.canonical,v.publicBound,v.count,v.entries,ok,((ThresholdSetupPort.decode_set_iff q L).1 d) ▸ hq⟩
      · simpa only [setup,d,if_neg ok] using v

theorem setup_run {τ : Type} (O : Adaptive.Host τ) (f : D.Fits) (q : Word) (s : Session) (v : D.Valid s) (hq : q.length≤D.T) :
    Relay.FwdRuns O (D.ports 0) (Inline.layout q [] (encode s)) (fun u =>
      PMF.pure (Inline.layout q (D.setup q s).1 (encode (D.setup q s).2),u)) ∧ (D.setup q s).1.length≤D.replyWidth := by
  have alloc := f.enough
  unfold allocation at alloc
  have ht : D.T≤D.B := by omega
  have sz : (encode s).length≤D.B := (D.state_bound s v).trans (by omega)
  obtain ⟨pk,phase,log⟩ := s
  have pub : pk.length≤D.B := v.publicBound.trans (by unfold stateWidth at alloc;omega)
  have shares := (ThresholdSetupPort.shares_bound D.p.n D.keyWidth D.key q (D.setup_keys f)).trans
    (show D.p.n*(2*D.keyWidth+1)≤D.B by omega)
  have eqn : (D.setupP).run (ThresholdSetupPacket.table q [] (encode (pk,phase,log)))=
      ThresholdSetupPacket.table q (D.setup q (pk,phase,log)).1 (encode (D.setup q (pk,phase,log)).2) := by
    cases phase with
    | active | aborted => apply ThresholdSetupPort.closed_session <;> rfl
    | fresh =>
      have noLog : log=[] := v.phase
      subst log
      have first := ThresholdSetupPort.compiled_reply D.p.n (D.p.t-1) D.B (D.j+1) D.key q pk (hq.trans ht) pub shares
      rw [ThresholdSetupPort.reply_game] at first
      cases h : decodeSet q with
      | none => simpa [setupP,setup,h,encode,ThresholdSetupPort.game] using first
      | some L =>
        have e := (ThresholdSetupPort.decode_set_iff q L).1 h
        have dk : D.key=share D.p.n D.ids := rfl
        by_cases ok : IsIndexSet D.p.n (D.p.t-1) L <;> by_cases hit : D.j.val+1∈L <;>
          simpa [setupP,setup,h,ok,hit,encode,ThresholdSetupPort.game,ThresholdSetupPacket.installed,ThresholdCCAIngress.live,
            ThresholdCCAReplay.history,ThresholdCCAReplay.table,Cascade.RedLookup.tableWord,encodeTuple_nil,e,sharesAt,dk] using first
  refine ⟨ThresholdPaddedPort.runs O D.Mc D.T D.B D.setupP (ThresholdSetupPort.shape ..).1 (ThresholdSetupPort.shape ..).2
    q _ _ _ hq ht sz eqn,?_⟩
  cases phase with
  | active | aborted => simp [setup]
  | fresh =>
    cases h : decodeSet q with
    | none => simp [setup,h]
    | some L =>
      by_cases auth : IsIndexSet D.p.n (D.p.t-1) L <;> by_cases hit : D.j.val+1∈L <;> simp [setup,h,auth,hit]
      have sub : ∀ i∈L.sort (·≤·),i∈GenericThresholdSig.IndexScan.indices D.p.n := by
        intro i hi; have mem := auth.1 (by simpa using hi)
        simpa [GenericThresholdSig.IndexScan.indices] using mem
      have row : (encodeTuple (sharesAt D.p.n D.ids L)).length≤D.p.n*(2*D.keyWidth+1) := by
        apply GenericThresholdDec.tuple_bound _ _ _ (by simp [sharesAt,auth.2];have := D.p.t_le;omega)
        intro w hw
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
        exact D.setup_keys f i (sub i hi)
      unfold replyWidth
      simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,Turing.MultiTapeTM.length_frame];omega

end Foundations.ThresholdCCAPorts.Data
