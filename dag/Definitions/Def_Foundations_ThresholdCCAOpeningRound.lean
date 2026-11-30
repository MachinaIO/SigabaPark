import Definitions.Def_Foundations_ThresholdCCAChallengeRound
import Definitions.Def_Foundations_ThresholdCCAReplyWidth

/-! # Total operational and size laws for both adaptive CCA channels -/
namespace Foundations.ThresholdCCAPorts.Data
open SigabaNeo SigabaNeo.Tape.Prog Cslib GenericThresholdDecC Threshold
open GenericThresholdSig (Word)
open ThresholdCCASession (Session encode)
variable (D : ThresholdCCAPorts.Data)

theorem dec_step {τ : Type} (O : Adaptive.Host τ) (pk c d : Word) (L : Finset ℕ) (log : Hybrid.ChallengeLog) (u : τ)
    (ad : ThresholdDec.IsAD D.p d) :
    let s : Session := (pk,.active L,log)
    let sk := GenericThresholdSig.SecurityTrace.hidden D.j D.secret
    D.handler O (ThresholdDec.decOp,encodeTuple [c,d]) (s,u) =
      if d∈log.map Prod.snd then PMF.pure ([],s,u) else
        (Adaptive.decrypt D.p D.b D.cipher D.j sk c d O [] u).map (fun r => (r.1,s,r.2)) := by
  intro s sk
  have parsed : decodeArgs 2 (encodeTuple [c,d])=some [c,d] := CPACipher.decodeArgs_encodeTuple [c,d]
  by_cases seen : d∈log.map Prod.snd <;>
    simp [handler,ThresholdCCASession.step,ThresholdCCASession.cap,ThresholdCCASession.strip,ThresholdCCASession.put,s,sk,
      ThresholdCCAHistoryProjection.handler,Adaptive.route,ThresholdDec.encOp,ThresholdDec.decOp,ThresholdDec.setupOp,
      ad,parsed,seen,PMF.map_comp,PMF.pure_map,Function.comp_def]

theorem dec_round {τ : Type} (O : Adaptive.Host τ) (f : D.Fits) (pk c d : Word) (L : Finset ℕ)
    (log : Hybrid.ChallengeLog) (v : D.Valid (pk,.active L,log)) (hq : (encodeTuple [c,d]).length≤D.T)
    (ad : ThresholdDec.IsAD D.p d) (ans : ∀ q u y,y∈(O (PKE.decOp,q) u).support → y.1.length≤PKE.cost D.cipher+1) :
    D.Round O ThresholdDec.decOp (encodeTuple [c,d]) (pk,.active L,log) := by
  have enough := f.enough;unfold allocation at enough
  have ht : D.T≤D.B := by omega
  have hb : PKE.cost D.cipher+1≤D.B := by omega
  have openBound := D.open_fit f
  have obs := D.dec_active O pk L log c d ht (by omega) hq ad ((D.state_bound _ v).trans (by omega))
    v.count (fun z hz => (v.entries z hz).trans ht) f.slots f.notLeft f.notRight f.index f.keys openBound.2 openBound.1
    (fun q u y hy => (ans q u y hy).trans hb)
  constructor
  · change Relay.FwdRuns O (D.ports 2) _ _
    by_cases hit : d∈log.map Prod.snd <;>
      simp only [dec_step D O pk c d L log _ ad,hit,ite_true,ite_false,PMF.pure_map,PMF.map_comp,observable,
        Function.comp_def,encode,ThresholdCCAPortRouting.reply] at * <;> exact obs
  · intro u r hr;rw [D.dec_step O pk c d L log u ad] at hr
    by_cases hit : d∈log.map Prod.snd
    · rw [if_pos hit,PMF.mem_support_pure_iff] at hr;subst r;exact ⟨v,Nat.zero_le _⟩
    · rw [if_neg hit] at hr
      obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      refine ⟨v,(ThresholdCCAReplyWidth.opening D.p D.b D.cipher D.j _ c d O u (fun q y hy => ans q u y hy) z hz).trans ?_⟩
      unfold replyWidth
      have le := Nat.mul_le_mul_left D.p.n (show 2*(PKE.cost D.cipher+1)+1≤2*D.B+1 by omega)
      omega

theorem round {τ : Type} (O : Adaptive.Host τ) (f : D.Fits)
    (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp D.p) D.sharing (ThresholdDec.IsMsg D.p) D.k)
    (encAns : ∀ q u y,y∈(O (PKE.encOp,q) u).support → y.1.length≤PKE.cost D.cipher)
    (decAns : ∀ q u y,y∈(O (PKE.decOp,q) u).support → y.1.length≤PKE.cost D.cipher+1)
    (o : Fin 3) (q : Word) (s : Session) (v : D.Valid s) (hq : q.length≤D.T) : D.Round O o q s := by
  fin_cases o
  · exact D.setup_round O f q s v hq
  · change D.Round O ThresholdDec.encOp q s
    obtain ⟨pk,phase,log⟩ := s
    cases phase with
    | fresh | aborted => exact D.inactive O f true q _ v hq rfl
    | active L =>
      by_cases syn : ThresholdCCAAdmission.admitted D.p true D.T q=true
      · obtain ⟨a,b,d,hd,va,vb,eqn,ad⟩ := (ThresholdCCARequestGate.encryption D.p D.T q hq).1 syn
        obtain rfl := StreamCipher.Handler.decodeArgs_eq_some hd
        exact D.enc_round O f pk a b d L log v hq va vb eqn ad width encAns
      · exact D.enc_malformed O f pk q L log v hq (Bool.eq_false_iff.mpr syn)
  · change D.Round O ThresholdDec.decOp q s
    obtain ⟨pk,phase,log⟩ := s
    cases phase with
    | fresh | aborted => exact D.inactive O f false q _ v hq rfl
    | active L =>
      by_cases syn : ThresholdCCAAdmission.admitted D.p false D.T q=true
      · obtain ⟨c,d,hd,ad⟩ := (ThresholdCCARequestGate.opening D.p D.T q hq).1 syn
        obtain rfl := StreamCipher.Handler.decodeArgs_eq_some hd
        exact D.dec_round O f pk c d L log v hq ad decAns
      · exact D.dec_malformed O f pk q L log v hq (Bool.eq_false_iff.mpr syn)

end Foundations.ThresholdCCAPorts.Data
