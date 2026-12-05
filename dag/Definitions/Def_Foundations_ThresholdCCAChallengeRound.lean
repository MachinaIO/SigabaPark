import Definitions.Def_Foundations_ThresholdCCARound

/-! # Accepted CCA encryption round and growth of the bounded private journal -/
namespace Foundations.ThresholdCCAPorts.Data
open SigabaNeo SigabaNeo.Tape.Prog Cslib GenericThresholdDecC Threshold
open GenericThresholdSig (Word)
open ThresholdCCASession (Session encode)
open ThresholdCCAHistoryProjection (erase)
variable (D : ThresholdCCAPorts.Data)

theorem enc_step {τ : Type} (O : Adaptive.Host τ) (pk a b d : Word) (L : Finset ℕ) (log : Hybrid.ChallengeLog) (u : τ)
    (va : ThresholdDec.IsMsg D.p a) (vb : ThresholdDec.IsMsg D.p b) (eqn : a.length=b.length) (ad : ThresholdDec.IsAD D.p d) :
    let s : Session := (pk,.active L,log)
    D.handler O (ThresholdDec.encOp,encodeTuple [a,b,d]) (s,u) =
      if log.length<D.K then
        (Adaptive.encrypt D.p D.b D.sharing D.cipher D.k D.j L pk (if D.outer then b else a) d O log u).map
          (fun r => (r.1,(pk,Adaptive.Phase.active L,erase r.2.1),r.2.2)) else PMF.pure ([],s,u) := by
  intro s
  have decode : decodeArgs 3 (encodeTuple [a,b,d])=some [a,b,d] := CPACipher.decodeArgs_encodeTuple [a,b,d]
  by_cases cap : log.length<D.K <;>
    simp [handler,ThresholdCCASession.step,ThresholdCCASession.cap,ThresholdCCASession.strip,ThresholdCCASession.put,s,
      ThresholdCCAHistoryProjection.handler,Adaptive.route,ThresholdDec.encOp,ThresholdDec.setupOp,
      va,vb,eqn,ad,decode,cap,show (D.K≤log.length) ↔ ¬log.length<D.K from by omega,PMF.map_comp,PMF.pure_map,Function.comp_def]

theorem enc_round {τ : Type} (O : Adaptive.Host τ) (f : D.Fits) (pk a b d : Word) (L : Finset ℕ)
    (log : Hybrid.ChallengeLog) (v : D.Valid (pk,.active L,log)) (hq : (encodeTuple [a,b,d]).length≤D.T)
    (va : ThresholdDec.IsMsg D.p a) (vb : ThresholdDec.IsMsg D.p b) (eqn : a.length=b.length) (ad : ThresholdDec.IsAD D.p d)
    (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp D.p) D.sharing (ThresholdDec.IsMsg D.p) D.k)
    (ans : ∀ q u y,y∈(O (PKE.encOp,q) u).support → y.1.length≤PKE.cost D.cipher) :
    D.Round O ThresholdDec.encOp (encodeTuple [a,b,d]) (pk,.active L,log) := by
  obtain ⟨ks,len,rfl⟩ := v.canonical
  let pk := encodeTuple ks
  let s : Session := (pk,.active L,log)
  let q := encodeTuple [a,b,d]
  have enough := f.enough;unfold allocation at enough
  have ht : D.T≤D.B := by omega
  have hb : PKE.cost D.cipher≤D.B := by omega
  have hd : d.length≤D.T := by simp [GGM.length_encodeTuple'] at hq;omega
  have syn := (ThresholdCCARequestGate.encryption D.p D.T q hq).2 ⟨a,b,d,CPACipher.decodeArgs_encodeTuple [a,b,d],va,vb,eqn,ad⟩
  have obs := D.enc_active O ks L log a b d ht (by omega) hq syn (by omega)
    ((D.state_bound _ v).trans (by omega)) v.count (fun z hz => (v.entries z hz).trans ht)
    (fun w hw => D.challenge_fit f pk L log ks v len rfl _ d w (by cases h : D.outer <;> simp_all) hd width hw)
    (fun q u y hy => (ans q u y hy).trans hb)
  have step := D.enc_step O pk a b d L log
  constructor
  · change Relay.FwdRuns O (D.ports 1) _ _
    by_cases cap : log.length<D.K
    · simp only [enc_step D O (encodeTuple ks) a b d L log _ va vb eqn ad,if_pos cap,PMF.map_comp,observable,Function.comp_def,encode,ThresholdCCAHistoryProjection.table] at *
      exact obs
    · simp only [enc_step D O (encodeTuple ks) a b d L log _ va vb eqn ad,if_neg cap,PMF.pure_map,observable,encode,ThresholdCCAPortRouting.reply] at *
      exact obs
  · intro u z hz
    rw [D.enc_step O _ _ _ _ _ _ _ va vb eqn ad] at hz
    by_cases cap : log.length<D.K
    · rw [if_pos cap] at hz
      obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      obtain ⟨response,c,hc,growth⟩ := Adaptive.encrypt_width D.p D.b D.sharing D.cipher D.k D.j L pk _ d O log u y
        (fun q z hz => ans q u z hz) hy
      have hlen : (erase y.2.1).length≤D.K := by simp [erase,growth];omega
      refine ⟨⟨v.canonical,v.publicBound,hlen,?_,v.phase⟩,?_⟩
      · intro element he
        change element∈erase y.2.1 at he
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
        rw [growth] at hw
        rcases List.mem_append.mp hw with old|new
        · exact v.entries w old
        · obtain rfl := List.mem_singleton.mp new;exact hd
      · apply response.trans
        unfold replyWidth
        have le := Nat.mul_le_mul_left D.p.n (show 2*PKE.cost D.cipher+1≤2*D.B+1 by omega)
        omega
    · rw [if_neg cap,PMF.mem_support_pure_iff] at hz;subst z;exact ⟨v,Nat.zero_le _⟩

end Foundations.ThresholdCCAPorts.Data
