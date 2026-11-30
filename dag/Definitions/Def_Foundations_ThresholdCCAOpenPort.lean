import Definitions.Def_Foundations_ThresholdCCAOpenPrepare
import Definitions.Def_Foundations_ThresholdCCAChallengePort

/-! # Joint ordinary-oracle execution of an authorized opening -/
namespace Foundations.ThresholdCCAOpenPort
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing GGMHM GenericThresholdDecC CSM
open GenericThresholdSig (Word)
open ThresholdCCAOpenPrepare (samples)

theorem complete {τ : Type} (C : CramerShoup.Comp) (O : Adaptive.Host τ) (p : ThresholdDec.Params)
    (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (B T : ℕ) (j : Fin p.n) (left right : List (Fin p.n)) (keys secrets : Fin p.n → Word)
    (st c d : Word) (Mc : Machine)
    (order : List.finRange p.n=left++j::right) (absL : j∉left) (absR : j∉right) (index : left.length=j.val)
    (valid : VectorGuard.check p.n (PKE.cost (base b E)) c=true)
    (hs : st.length≤B) (hq : (encodeTuple [c,d]).length≤B) (ht : (encodeTuple [c,d]).length≤T)
    (hwidth : T+20*B+30≤nn C)
    (hp : ∀ f∈ThresholdSigningJobs.prefixes (ThresholdDec.paramsWord p) ((left++right).map keys),f.length≤B)
    (hv : ∀ xs∈(samples p b S E ((left++right).map keys) c d).support,(encodeTuple xs).length≤B)
    (hraw : (Adaptive.part p (PKE.cost (base b E)) c j).length≤B)
    (haux : ∀ i∈left++right,ThresholdDec.dec p (implementation p b S E) (keys i) c d =
      (PKE.dec b E (secrets i) (Adaptive.part p (PKE.cost (base b E)) c i)).map (untag b d))
    (ans : ∀ u y,y∈(O (PKE.decOp,Adaptive.part p (PKE.cost (base b E)) c j) u).support → y.1.length≤B)
    (hm : (ThresholdCCAOpenPrepare.machine p b S E B j ((left++right).map keys)).tapes≤Mc.tapes)
    (hn : (ThresholdCCAOpenResume.machine B j).tapes≤Mc.tapes) :
    let M := ThresholdCCAOpenPrepare.machine p b S E B j ((left++right).map keys)
    let N := ThresholdCCAOpenResume.machine B j
    let q := encodeTuple [c,d]
    (∃ F : QueryPhase.Call (n:=EtMR.nT Mc) (ops:=2), QueryPhase.At (ExchangeRoutine.engine C PKE.decOp Mc M N hm hn T B false)
      (ExchangeRoutine.clock C M N T B (4*nn C+4+M.cost+N.cost) false) (EtMR.G Mc q (EtMR.lv [] st)) F) ∧
    Relay.FwdRuns O (ExchangeRoutine.routine C PKE.decOp Mc M N hm hn T B (4*nn C+4+M.cost+N.cost) false)
      (Inline.layout q [] st) (fun u => (Adaptive.decrypt p b E j secrets c d O [] u).map (fun r => (Inline.layout q r.1 st,r.2))) := by
  intro M N q
  let ks := (left++right).map keys
  let μ := samples p b S E ks c d
  let target := Adaptive.part p (PKE.cost (base b E)) c j
  let saved := fun xs : List Word => encodeTuple [d,encodeTuple xs,st]
  let out := fun (xs : List Word) (a : Word) => PMF.pure
    (encodeTuple (xs.take j++GenericThresholdDec.untag d (a.take B)::xs.drop j),st)
  have hd : d.length≤B := by simp [GGM.length_encodeTuple'] at hq;omega
  have cut : q.take (T+1)=q := List.take_of_length_le (ht.trans (Nat.le_succ _))
  have lim : CommitQuery.limit C B=B := Nat.min_eq_left (by omega)
  have len (xs : List Word) (hx : xs∈μ.support) : xs.length=left.length+right.length := by
    simpa [ks] using (GenericThresholdDec.seq_get _ _ hx).1
  have prep := ThresholdCCAOpenPrepare.law p b S E B j ks st c d valid hs hq hp hv
  have first : M.run (LocalRoutine.input false st (q.take (T+1))) = μ.map (fun xs => encodeTuple [target,saved xs]) := by
    rw [LocalRoutine.input,cut,if_neg (by decide)];exact prep
  have tr := ThresholdHostedBatch.transaction C O PKE.decOp Mc M N hm hn T B (4*nn C+4+M.cost+N.cost) q st
    (by omega) (by omega) (by omega) (by have := Machine.time_le_cost M;omega) (by have := Machine.time_le_cost N;omega)
    (by change q.length≤B at hq;simp [LocalRoutine.input,cut,GGM.length_encodeTuple'];omega)
    μ (fun _ => target) saved out first
    (by intro xs hx;have v := hv xs hx;constructor
        · change target.length≤B at hraw;omega
        · simp only [saved,encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame];omega)
    (by intro xs hx a
        have l := len xs hx
        have k : (xs.take j).length=j.val := by simp [l,←index]
        have v := hv xs hx
        have un := ThresholdCCAOpenResume.law B (xs.take j) (xs.drop j) (a.take B) d st (List.length_take_le ..) hd hs
          (by simpa using v) (by
            intro z hz
            obtain ⟨l,r,e⟩ := List.mem_iff_append.mp ((List.take_sublist ..).subset hz)
            rw [e,encodeTuple_append',encodeTuple_cons,List.length_append,List.length_append,MultiTapeTM.length_frame] at v
            omega)
        simpa only [lim,k,List.take_append_drop,N,saved,out,PMF.pure_map,encodeTuple_cons] using un)
    (by intro xs hx a r hr
        obtain rfl := (PMF.mem_support_pure_iff ..).mp hr
        have v := hv xs hx
        have w : (encodeTuple (xs.take j)).length+(encodeTuple (xs.drop j)).length≤B := by
          rwa [←List.length_append,←encodeTuple_append',List.take_append_drop]
        have size := (ThresholdCCAOpenResume.untag_length d (a.take B)).trans (List.length_take_le ..)
        constructor
        · change (encodeTuple (xs.take j++GenericThresholdDec.untag d (a.take B)::xs.drop j)).length<_
          simp [encodeTuple_append',encodeTuple_cons,MultiTapeTM.length_frame];omega
        · change st.length<_;omega)
  constructor
  · refine ⟨_,ExchangeRoutine.at_engine C PKE.decOp Mc M N hm hn T B (4*nn C+4+M.cost+N.cost) false q st
      (by omega) (by omega) (by omega) ?_ (by have := Machine.time_le_cost M;omega) (by have := Machine.time_le_cost N;omega) ?_⟩
    · change q.length≤B at hq;simp [LocalRoutine.input,cut,GGM.length_encodeTuple'];omega
    · rw [first]
      intro packet hpkt
      obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hpkt
      have v := hv z hz
      change target.length≤B at hraw
      refine ⟨_,_,rfl,by omega,?_⟩
      simp only [saved,encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame];omega
  · apply Eq.mp (congrArg (Relay.FwdRuns O _ _) ?_) tr
    funext u
    let D := fun i => (PKE.dec b E (secrets i) (Adaptive.part p (PKE.cost (base b E)) c i)).map (untag b d)
    have aux : μ=Threshold.seqPMF ((left++right).map D) := by
      unfold μ samples ks
      rw [List.map_map]
      exact congrArg Threshold.seqPMF (List.map_congr_left haux)
    simp only [Adaptive.decrypt,valid,ite_true,order,ThresholdSplice.exchange left right j absL absR,
      Adaptive.targetDec,List.map_nil,List.not_mem_nil,if_false,PMF.bind_map,PMF.map_bind]
    rw [PMF.bind_comm]
    apply Probability.PMF.bind_congr_on_support
    intro y hy
    simp only [PMF.map_comp,Function.comp_def,aux,D,out,List.take_of_length_le (ans _ _ hy),PMF.pure_map,index]
    exact PMF.bind_pure_comp ..

theorem joint {τ : Type} (C : CramerShoup.Comp) (O : Adaptive.Host τ) (p : ThresholdDec.Params)
    (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (B T : ℕ) (j : Fin p.n) (left right : List (Fin p.n)) (keys secrets : Fin p.n → Word)
    (st c d : Word) (Mc : Machine)
    (order : List.finRange p.n=left++j::right) (absL : j∉left) (absR : j∉right) (index : left.length=j.val)
    (valid : VectorGuard.check p.n (PKE.cost (base b E)) c=true)
    (hs : st.length≤B) (hq : (encodeTuple [c,d]).length≤B) (ht : (encodeTuple [c,d]).length≤T)
    (hwidth : T+20*B+30≤nn C)
    (hp : ∀ f∈ThresholdSigningJobs.prefixes (ThresholdDec.paramsWord p) ((left++right).map keys),f.length≤B)
    (hv : ∀ xs∈(samples p b S E ((left++right).map keys) c d).support,(encodeTuple xs).length≤B)
    (hraw : (Adaptive.part p (PKE.cost (base b E)) c j).length≤B)
    (haux : ∀ i∈left++right,ThresholdDec.dec p (implementation p b S E) (keys i) c d =
      (PKE.dec b E (secrets i) (Adaptive.part p (PKE.cost (base b E)) c i)).map (untag b d))
    (ans : ∀ u y,y∈(O (PKE.decOp,Adaptive.part p (PKE.cost (base b E)) c j) u).support → y.1.length≤B)
    (hm : (ThresholdCCAOpenPrepare.machine p b S E B j ((left++right).map keys)).tapes≤Mc.tapes)
    (hn : (ThresholdCCAOpenResume.machine B j).tapes≤Mc.tapes) :
    let M := ThresholdCCAOpenPrepare.machine p b S E B j ((left++right).map keys)
    let N := ThresholdCCAOpenResume.machine B j
    let q := encodeTuple [c,d]
    Relay.FwdRuns O (ExchangeRoutine.routine C PKE.decOp Mc M N hm hn T B (4*nn C+4+M.cost+N.cost) false)
      (Inline.layout q [] st) (fun u => (Adaptive.decrypt p b E j secrets c d O [] u).map (fun r => (Inline.layout q r.1 st,r.2))) :=
  (complete C O p b S E B T j left right keys secrets st c d Mc order absL absR index valid hs hq ht hwidth hp hv hraw haux ans hm hn).2

end Foundations.ThresholdCCAOpenPort
