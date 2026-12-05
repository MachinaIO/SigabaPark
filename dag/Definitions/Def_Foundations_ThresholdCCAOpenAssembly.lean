import Definitions.Def_Foundations_ThresholdCCAPorts

/-! # End-to-end opening round on the ordinary CCA channel -/
namespace Foundations.ThresholdCCAPorts.Data
open SigabaNeo Cslib Turing GGMHM CSM EtMR GenericThresholdDecC
open GenericThresholdSig (Word Key)
open ThresholdCCAIngress (live)
open ThresholdCCAPortRouting (reply)
variable (D : ThresholdCCAPorts.Data)

theorem dec_active {τ : Type} (O : Adaptive.Host τ) (pk : Word) (L : Finset ℕ) (log : Hybrid.ChallengeLog)
    (c d : Word) (ht : D.T≤D.B) (hb : 1≤D.B) (hq : (encodeTuple [c,d]).length≤D.T)
    (ad : ThresholdDec.IsAD D.p d)
    (hs : (live pk (encFinset L) (ThresholdCCAReplay.history log)).length≤D.B)
    (hk : log.length≤D.K) (hw : ∀ z∈log,z.2.length≤D.B)
    (order : List.finRange D.p.n=D.left++D.j::D.right) (al : D.j∉D.left) (ar : D.j∉D.right) (idx : D.left.length=D.j.val)
    (keys : ∀ i∈D.left++D.right,∃ z : Key,z∈(PKE.keyGen D.b D.cipher).support ∧ z.2=D.secret i)
    (hp : ∀ f∈ThresholdSigningJobs.prefixes (ThresholdDec.paramsWord D.p) D.aux,f.length≤D.B)
    (vsize : D.aux.length*(2*((implementation D.p D.b D.sharing D.cipher).machine ThresholdDec.Alg.dec).time+1)≤D.B)
    (ans : ∀ q u y,y∈(O (PKE.decOp,q) u).support → y.1.length≤D.B) :
    let st := live pk (encFinset L) (ThresholdCCAReplay.history log)
    let q := encodeTuple [c,d]
    let sk := GenericThresholdSig.SecurityTrace.hidden D.j D.secret
    Relay.FwdRuns O (D.ports 2) (Inline.layout q [] st)
      (if d∈log.map Prod.snd then reply D.Mc q [] st else fun u =>
        (Adaptive.decrypt D.p D.b D.cipher D.j sk c d O [] u).map (fun r => (Inline.layout q r.1 st,r.2))) := by
  classical
  intro st q sk
  let cap := PKE.cost (base D.b D.cipher)
  let μ : τ → PMF (SigabaNeo.Tape.Store (nT D.Mc) × τ) := fun u =>
    (Adaptive.decrypt D.p D.b D.cipher D.j sk c d O [] u).map (fun r => (Inline.layout q r.1 st,r.2))
  have hd : c.length≤D.B ∧ d.length≤D.B := by have lim := hq.trans ht;simp [GGM.length_encodeTuple'] at lim;omega
  have syn := (ThresholdCCARequestGate.opening D.p D.T q hq).2 ⟨c,d,CPACipher.decodeArgs_encodeTuple [c,d],ad⟩
  let HV := ThresholdCCAPortRouting.branch D.Mc D.T D.B (ThresholdCCAVectorGate.code D.T D.p.n cap) D.decPort
    (ThresholdCCAPortRouting.malformed D.Mc D.p.n D.T D.B)
  have vec : ThresholdCCABranch.Cert O D.Mc HV.machine HV.time q st μ := by
    have inner := ThresholdCCAPortRouting.vector_run O D.Mc D.T D.B D.p.n cap D.decPort c d st hq ht hs hb μ
    have ready : VectorGuard.check D.p.n cap c=true →
        ThresholdCCABranch.Cert O D.Mc D.decPort.machine D.decPort.time q st μ := by
      intro ok
      have rawSize : (Adaptive.part D.p cap c D.j).length≤D.B := by
        have eqn := (ThresholdCCAVectorGate.comparison _ _ _).1 ok
        let xs := GenericThresholdSig.ShareTape.parts cap D.p.n c
        have hn : xs.length=D.p.n := GenericThresholdSig.ShareTape.parts_len ..
        have hi : D.j.val<xs.length := by rw [hn];exact D.j.isLt
        have field := List.getElem_mem hi
        obtain ⟨l,r,e⟩ := List.mem_iff_append.mp field
        have h : (encodeTuple xs).length≤D.B := by change c=encodeTuple xs at eqn;rw [←eqn];exact hd.1
        rw [e,encodeTuple_append',SigabaNeo.Tape.Prog.encodeTuple_cons,List.length_append,List.length_append,MultiTapeTM.length_frame] at h
        change (xs.getD D.j []).length≤D.B
        rw [List.getD_eq_getElem _ _ hi];omega
      have both := ThresholdCCAOpenPort.complete D.C O D.p D.b D.sharing D.cipher D.B D.T D.j D.left D.right D.indexed sk
        st c d D.Mc order al ar idx ok hs (hq.trans ht) hq D.capacity hp (fun xs hx =>
          (ThresholdCCAOpenWidth.batch D.p D.b D.sharing D.cipher D.aux c d xs hx).trans vsize) rawSize (by
          intro i hi
          obtain ⟨z,hz,eqn⟩ := keys i hi
          have ne : i≠D.j := by rintro rfl;simpa [al,ar] using hi
          have law := ThresholdCCAOpenWidth.single D.p D.b D.sharing D.cipher i z hz c d ad
          simpa [indexed,sk,GenericThresholdSig.SecurityTrace.hidden,ne,eqn,show VectorGuard.check D.p.n (PKE.cost (base D.b D.cipher)) c=true from ok] using law)
        (ans _) D.uPad D.vPad
      exact ThresholdCCABranch.certify O D.Mc _ _ q st μ both.1 both.2
    specialize inner ready
    by_cases ok : VectorGuard.check D.p.n cap c=true
    · simpa only [ok,ite_true] using inner
    · have rejected : μ=reply D.Mc q (ThresholdCCAPortRouting.nullVector D.p.n) st := by
        funext u;simp [μ,Adaptive.decrypt,show VectorGuard.check D.p.n (PKE.cost (base D.b D.cipher)) c≠true from ok,reply,ThresholdCCAPortRouting.nullVector,PMF.pure_map]
      rw [rejected];simpa only [if_neg ok] using inner
  have routed := ThresholdCCAPortRouting.live_run O D.p false D.Mc D.T D.B D.K HV pk (encFinset L) q c d log μ hq ht hb hs syn
    (fun _ => rfl) hd.1 hd.2 hk hw (fun _ => vec)
  apply ThresholdCCABranch.forwards O D.Mc (D.ports 2).machine (D.ports 2).time q st _
  change ThresholdCCABranch.Cert O D.Mc (ThresholdCCAPortRouting.guarded D.p false D.Mc D.T D.B D.K HV).machine (ThresholdCCAPortRouting.guarded D.p false D.Mc D.T D.B D.K HV).time q st _
  by_cases old : d∈log.map Prod.snd <;> simpa [old,st,μ] using routed

end Foundations.ThresholdCCAPorts.Data
