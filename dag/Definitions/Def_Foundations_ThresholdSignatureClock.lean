import Definitions.Def_Foundations_ThresholdSignaturePorts

/-! # Session and reply bounds for every operation of the signature driver -/
namespace Foundations.ThresholdSignaturePorts.Data
open SigabaNeo Cslib GenericThresholdSig ThresholdSignatureSession
open GenericThresholdSig.IndexScan (indices)
variable (D : Data)

def pkBound := D.before.length+D.viewBound+D.afterKey.length
def Valid (s : Session) : Prop := s.1.length≤D.pkBound ∧
  match s.2 with | .live q => q.length≤D.T | _ => True

theorem state_bound (s : Session) (h : D.Valid s) (fit : 2*D.pkBound+2*D.T+3≤D.B) :
    (enc s).length≤D.B := by
  obtain ⟨pk,phase⟩ := s
  cases phase <;> simp [Valid,enc,ThresholdSetupPacket.fresh,ThresholdSetupPacket.installed,GGM.length_encodeTuple'] at * <;> omega

theorem setup_preserves (q : Word) (s : Session) (hq : q.length≤D.T) (h : D.Valid s) :
    D.Valid (ThresholdSignatureSession.setup D.p D.j D.shares q s).2 := by
  obtain ⟨pk,phase⟩ := s
  cases phase with
  | waiting =>
    cases hm : (GenericThresholdSig.Adaptive.setup D.p D.j pk D.shares q).2 <;>
      simp [ThresholdSignatureSession.setup,hm,remember,Valid,h.1,hq]
  | live | stopped => exact h

theorem setup_width (q : Word) (s : Session) (h : D.Valid s) (hp : D.pkBound≤D.B)
    (hk : ∀ i ∈ indices D.p.n,(D.key i).length≤Signature.cost D.signer)
    (hv : D.p.n*(2*Signature.cost D.signer+1)≤D.B) :
    (ThresholdSignatureSession.setup D.p D.j D.shares q s).1.length≤6*D.B+3 := by
  obtain ⟨pk,phase⟩ := s
  cases phase with
  | waiting =>
    have e := congrArg Prod.fst (setup_waiting D.p D.j pk D.shares q)
    rw [←ThresholdSetupPort.reply_game] at e
    change (ThresholdSignatureSession.setup _ _ _ q (pk,.waiting)).1=_ at e
    rw [e]
    have hpk : pk.length≤D.B := h.1.trans hp
    have small := (ThresholdSetupPort.shares_bound D.p.n (Signature.cost D.signer) D.key q hk).trans hv
    change (encodeTuple ((IndexScan.scan (indices D.p.n) q).1.map (Threshold.share D.p.n D.shares))).length≤D.B at small
    unfold ThresholdSetupPort.reply ThresholdSetupPacket.outcome
    dsimp only
    split
    · split <;> simp only [SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,List.length_append,List.length_nil,Turing.MultiTapeTM.length_frame] <;> omega
    · simp
  | live | stopped => simp [ThresholdSignatureSession.setup]

private theorem list_draw (is : List ℕ) (D : ℕ → PMF Word) (B : ℕ)
    (h : ∀ i w,w∈(D i).support → w.length≤B) (ws : List Word)
    (hw : ws∈(Threshold.seqPMF (is.map D)).support) : ws.length=is.length ∧ ∀ w∈ws,w.length≤B := by
  induction is generalizing ws with
  | nil => simp [Threshold.seqPMF] at hw;subst ws;simp
  | cons i is ih =>
    simp only [List.map_cons,Threshold.seqPMF,List.foldr_cons,PMF.mem_support_bind_iff] at hw
    obtain ⟨x,hx,hw⟩ := hw
    obtain ⟨xs,hxs,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
    obtain ⟨l,t⟩ := ih xs hxs
    constructor
    · simp [l]
    · intro w hw;rcases List.mem_cons.mp hw with rfl|hw
      · exact h i _ hx
      · exact t w hw

theorem exchange_width {τ : Type} (O : Fin 1 × Word → StateT τ PMF Word) (q : Word) (u : τ)
    (cap : Signature.cost D.signer≤D.B) (ho : ∀ y∈(O (0,q) u).support,y.1.length≤D.B)
    (r : List Word × τ) (hr : r ∈ (ThresholdOracleBatch.exchange (indices D.p.n) (D.j.val+1) (O (0,q) u)
      (fun i => Signature.sign D.b D.signer (D.key i) q)).support) :
    (encodeTuple r.1).length≤D.p.n*(2*D.B+1) := by
  unfold ThresholdOracleBatch.exchange at hr
  obtain ⟨a,ha,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
  obtain ⟨xs,hxs,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  obtain ⟨hl,hb⟩ := list_draw _ _ D.B (fun i w hw => by
    change w∈(if i=D.j.val+1 then PMF.pure a.1 else Signature.sign D.b D.signer (D.key i) q).support at hw
    split at hw
    · rw [PMF.mem_support_pure_iff] at hw;exact hw ▸ ho a ha
    · exact (SignTape.width _ _ _ _ _ hw).trans cap) xs hxs
  exact GenericThresholdDec.tuple_bound xs _ _ (by simpa [indices] using hl.le) hb

end Foundations.ThresholdSignaturePorts.Data
