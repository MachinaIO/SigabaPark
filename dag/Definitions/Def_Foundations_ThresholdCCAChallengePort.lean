import Definitions.Def_Foundations_ThresholdCCAIngress
import Definitions.Def_Foundations_ThresholdHostedBatch
import Definitions.Def_Foundations_ThresholdCCAHistoryProjection

/-! # An accepted threshold challenge against the ordinary CCA channel -/
namespace Foundations.ThresholdCCAChallengePort
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib GGMHM CSM GenericThresholdDec GenericThresholdDecC
open GenericThresholdSig (Word)
open ThresholdCCAPrepare (request draws)
open ThresholdCCAIngress (live)

noncomputable def first (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (B k : ℕ) (j : Fin p.n) (outer : Bool) :=
  (ThresholdCCAIngress.machine B outer (SecretSharing.paramsWord words (sp p))).andThenLin
    (ThresholdCCAPrepare.machine p b S E B k j)

noncomputable def samples (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (L : Finset ℕ) (pk m d : Word) :=
  (SecretSharing.share (Z:=words) (sp p) S m).bind (fun w =>
    (draws p b E k j L pk w d).map fun cs => (w,cs))

theorem supported (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (L : Finset ℕ) (pk m d : Word) (z : Word × List Word) :
    z∈(samples p b S E k j L pk m d).support ↔
      z.1∈(SecretSharing.share (Z:=words) (sp p) S m).support ∧ z.2∈(draws p b E k j L pk z.1 d).support := by
  obtain ⟨w,cs⟩ := z
  simp [samples,PMF.mem_support_bind_iff,PMF.mem_support_map_iff]
  aesop

def saved (d st : Word) (z : Word × List Word) := encodeTuple [encodeTuple z.2,d,st]
def advance (st d : Word) := ThresholdCCAResume.updated st d

theorem complete {τ : Type} (C : CramerShoup.Comp) (O : Adaptive.Host τ)
    (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (B k T : ℕ) (j : Fin p.n) (L : Finset ℕ) (ks : List Word) (outer : Bool) (m₀ m₁ d : Word)
    (log : Hybrid.ChallengeLog) (Mc : Machine)
    (hm : (first p b S E B k j outer).tapes≤Mc.tapes) (hn : (ThresholdCCAResume.machine B j).tapes≤Mc.tapes)
    (hwidth : T+20*B+30≤nn C)
    (pw : (SecretSharing.paramsWord words (sp p)).length≤B)
    (query : (encodeTuple [m₀,m₁,d]).length≤B) (ht : (encodeTuple [m₀,m₁,d]).length≤T)
    (hs : (live (encodeTuple ks) (encFinset L) (ThresholdCCAReplay.history log)).length≤B)
    (fit : ∀ w∈(SecretSharing.share (Z:=words) (sp p) S (if outer then m₁ else m₀)).support,
      ThresholdCCAPrepare.Fits p b E B k j L ks w d (live (encodeTuple ks) (encFinset L) (ThresholdCCAReplay.history log)))
    (ans : ∀ q u y,y∈(O (PKE.encOp,q) u).support → y.1.length≤B) :
    let M := first p b S E B k j outer
    let N := ThresholdCCAResume.machine B j
    let q := encodeTuple [m₀,m₁,d]
    let pk := encodeTuple ks
    let st := live pk (encFinset L) (ThresholdCCAReplay.history log)
    (∃ F : QueryPhase.Call (n:=EtMR.nT Mc) (ops:=2), QueryPhase.At (ExchangeRoutine.engine C PKE.encOp Mc M N hm hn T B false)
      (ExchangeRoutine.clock C M N T B (4*nn C+4+M.cost+N.cost) false) (EtMR.G Mc q (EtMR.lv [] st)) F) ∧
    Relay.FwdRuns O (ExchangeRoutine.routine C PKE.encOp Mc M N hm hn T B (4*nn C+4+M.cost+N.cost) false)
      (Inline.layout q [] st) (fun u =>
        (Adaptive.encrypt p b S E k j L pk (if outer then m₁ else m₀) d O log u).map
          (fun r => (Inline.layout q r.1 (live pk (encFinset L) (ThresholdCCAReplay.history r.2.1)),r.2.2))) := by
  intro M N q pk st
  let m := if outer then m₁ else m₀
  let μ := samples p b S E k j L pk m d
  let req := fun z : Word × List Word => request p k j z.1 d
  let out := fun (z : Word × List Word) (a : Word) => PMF.pure
    (encodeTuple (z.2.set j (a.take B)),advance st d)
  have hd : d.length≤B := by have h := query;simp [GGM.length_encodeTuple'] at h;omega
  have hmLen : m.length≤B := by have h := query;simp [GGM.length_encodeTuple'] at h;cases outer <;> simp [m] <;> omega
  have pkLen : pk.length≤B ∧ (encFinset L).length≤B := by
    have h := hs;change (live pk (encFinset L) _).length≤B at h
    simp [live,GGM.length_encodeTuple'] at h;omega
  have size := show (encodeTuple [encodeTuple [SecretSharing.paramsWord words (sp p),m],pk,encFinset L,d,st]).length≤ThresholdCCAResume.cap B by
    change st.length≤B at hs
    simp only [ThresholdCCAResume.cap,encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame];omega
  have head := ThresholdCCAIngress.law B outer (SecretSharing.paramsWord words (sp p)) pk (encFinset L)
    (ThresholdCCAReplay.history log) m₀ m₁ d hs query pw
  have main := ThresholdCCAPrepare.law p b S E B k j L ks m d st fit size
  have firstLaw : M.run (LocalRoutine.input false st (q.take (T+1)))=μ.map (fun z => encodeTuple [req z,saved d st z]) := by
    rw [LocalRoutine.input,if_neg (by decide),List.take_of_length_le (ht.trans (Nat.le_succ T))]
    change ((ThresholdCCAIngress.machine B outer _).andThenLin _).run _=_
    rw [Machine.run_andThenLin,head,PMF.pure_bind,main]
    simp only [μ,samples,PMF.map_bind,PMF.map_comp,Function.comp_def,saved,req,pk]
  have dataFit (z : Word × List Word) (hz : z∈μ.support) :
      (req z).length≤B ∧ (encodeTuple z.2).length≤B ∧ z.2.length=p.n := by
    obtain ⟨w,cs⟩ := z
    obtain ⟨hw,hc⟩ := (supported ..).mp hz
    obtain ⟨len,_⟩ := GenericThresholdDec.seq_get _ _ hc
    refine ⟨(fit w hw).lr,(fit w hw).vector cs hc,?_⟩
    simpa using len
  have lim : CommitQuery.limit C B=B := Nat.min_eq_left (by omega)
  have tr := ThresholdHostedBatch.transaction C O PKE.encOp Mc M N hm hn T B (4*nn C+4+M.cost+N.cost) q st
    (by omega) (by change st.length≤B at hs;omega) (by omega) (by have := Machine.time_le_cost M;omega)
    (by have := Machine.time_le_cost N;omega)
    (by change st.length≤B at hs;change q.length≤B at query
        simp [LocalRoutine.input,List.take_of_length_le (ht.trans (Nat.le_succ T)),GGM.length_encodeTuple'];omega)
    μ req (saved d st) out firstLaw
    (by intro z hz;obtain ⟨rq,vec,_⟩ := dataFit z hz;change st.length≤B at hs
        constructor
        · omega
        · simp only [saved,encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame]; omega)
    (by intro z hz a
        obtain ⟨_,vec,len⟩ := dataFit z hz
        have h := ThresholdCCAResume.law B j z.2 (a.take B) d st (by rw [len];exact j.isLt) (List.length_take_le ..) vec hd hs
        simpa only [lim,N,saved,out,advance,encodeTuple_cons,PMF.pure_map] using h)
    (by intro z hz a r hr
        obtain ⟨_,vec,len⟩ := dataFit z hz
        obtain rfl := (PMF.mem_support_pure_iff ..).mp hr
        have h := (ThresholdCCAResume.overwrite B j z.2 (a.take B) (by rw [len];exact j.isLt) (List.length_take_le ..) vec).2
        have sh := hs;change st.length≤B at sh
        constructor
        · change (encodeTuple (z.2.set j (a.take B))).length<_;omega
        · change (advance st d).length<_
          simp [advance,ThresholdCCAResume.updated,ThresholdCCAReplay.entry,GGM.encE,MultiTapeTM.length_frame,GGM.length_encodeTuple'];omega)
  constructor
  · refine ⟨_,ExchangeRoutine.at_engine C PKE.encOp Mc M N hm hn T B (4*nn C+4+M.cost+N.cost) false q st
      (by omega) (by change st.length≤B at hs;omega) (by omega) ?_ (by have := Machine.time_le_cost M;omega) (by have := Machine.time_le_cost N;omega) ?_⟩
    · change st.length≤B at hs;change q.length≤B at query
      simp [LocalRoutine.input,List.take_of_length_le (ht.trans (Nat.le_succ T)),GGM.length_encodeTuple'];omega
    · rw [firstLaw]
      intro packet hpkt
      obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hpkt
      obtain ⟨rq,vec,_⟩ := dataFit z hz
      change st.length≤B at hs
      refine ⟨_,_,rfl,by omega,?_⟩
      simp only [saved,encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame];omega
  · apply Eq.mp (congrArg (Relay.FwdRuns O _ _) ?_) tr
    funext u
    rw [ThresholdDecReplace.challenge,PMF.map_bind]
    simp only [μ,samples,PMF.bind_bind,PMF.bind_map,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro w hw
    apply Probability.PMF.bind_congr_on_support
    intro cs hc
    simp only [Function.comp_apply,req,out,PMF.pure_map,PMF.map_comp]
    simp only [PMF.map]
    apply Probability.PMF.bind_congr_on_support
    intro y hy
    simp [Function.comp_def,List.take_of_length_le (ans _ u y hy),advance,st,live,ThresholdCCAResume.updated,
      ThresholdCCAReplay.append_record,request,List.append_assoc]

theorem joint {τ : Type} (C : CramerShoup.Comp) (O : Adaptive.Host τ)
    (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (B k T : ℕ) (j : Fin p.n) (L : Finset ℕ) (ks : List Word) (outer : Bool) (m₀ m₁ d : Word)
    (log : Hybrid.ChallengeLog) (Mc : Machine)
    (hm : (first p b S E B k j outer).tapes≤Mc.tapes) (hn : (ThresholdCCAResume.machine B j).tapes≤Mc.tapes)
    (hwidth : T+20*B+30≤nn C)
    (pw : (SecretSharing.paramsWord words (sp p)).length≤B)
    (query : (encodeTuple [m₀,m₁,d]).length≤B) (ht : (encodeTuple [m₀,m₁,d]).length≤T)
    (hs : (live (encodeTuple ks) (encFinset L) (ThresholdCCAReplay.history log)).length≤B)
    (fit : ∀ w∈(SecretSharing.share (Z:=words) (sp p) S (if outer then m₁ else m₀)).support,
      ThresholdCCAPrepare.Fits p b E B k j L ks w d (live (encodeTuple ks) (encFinset L) (ThresholdCCAReplay.history log)))
    (ans : ∀ q u y,y∈(O (PKE.encOp,q) u).support → y.1.length≤B) :
    let M := first p b S E B k j outer
    let N := ThresholdCCAResume.machine B j
    let q := encodeTuple [m₀,m₁,d]
    let pk := encodeTuple ks
    let st := live pk (encFinset L) (ThresholdCCAReplay.history log)
    Relay.FwdRuns O (ExchangeRoutine.routine C PKE.encOp Mc M N hm hn T B (4*nn C+4+M.cost+N.cost) false)
      (Inline.layout q [] st) (fun u =>
        (Adaptive.encrypt p b S E k j L pk (if outer then m₁ else m₀) d O log u).map
          (fun r => (Inline.layout q r.1 (live pk (encFinset L) (ThresholdCCAReplay.history r.2.1)),r.2.2))) :=
  (complete C O p b S E B k T j L ks outer m₀ m₁ d log Mc hm hn hwidth pw query ht hs fit ans).2

open MerkleBounds in
theorem first_cost {ι : Type} {z : ι → ℕ} (p : ι → ThresholdDec.Params) (b : ι → PKE.Params)
    (S : ι → Impl SecretSharing.sig) (E : ι → Impl PKE.sig) (B k : ι → ℕ) (j : ∀ i,Fin (p i).n)
    (outer : ι → Bool) (hb : Poly z B) (hk : Poly z k) (hn : Poly z (fun i => (p i).n))
    (hpw : Poly z (fun i => (PKE.paramsWord (b i)).length))
    (hsp : Poly z (fun i => (SecretSharing.paramsWord words (sp (p i))).length))
    (hs : Poly z (fun i => ((S i).machine SecretSharing.Alg.share).cost)) (he : Poly z (fun i => PKE.cost (E i))) :
    Poly z (fun i => (first (p i) (b i) (S i) (E i) (B i) (k i) (j i) (outer i)).cost) := by
  exact GenericThresholdSig.KeyGenTape.seqCost
    (((const KM).mul (((const 100000).mul ((hb.add hsp).add (const 1))).pow 2)).of_le
      (fun i => ThresholdCCAIngress.cost (B i) (outer i) _))
    (ThresholdCCAPrepare.cost p b S E B k j hb hk hn hpw hs he)

theorem resources (C : CramerShoup.Comp) (p : ThresholdDec.Params) (b : PKE.Params)
    (S : Impl SecretSharing.sig) (E : Impl PKE.sig) (B k T : ℕ) (j : Fin p.n) (outer : Bool)
    (Mc : Machine) (hm : (first p b S E B k j outer).tapes≤Mc.tapes)
    (hn : (ThresholdCCAResume.machine B j).tapes≤Mc.tapes) :
    let M := first p b S E B k j outer
    let N := ThresholdCCAResume.machine B j
    let clock := 4*nn C+4+M.cost+N.cost
    let R := ExchangeRoutine.routine C PKE.encOp Mc M N hm hn T B clock false
    let y := T+clock+1
    R.time ≤ 1000000*y^2 ∧ Fintype.card R.State ≤ 1000000*y^2 := by
  apply RedJointCost.exchange
  all_goals omega

end Foundations.ThresholdCCAChallengePort
