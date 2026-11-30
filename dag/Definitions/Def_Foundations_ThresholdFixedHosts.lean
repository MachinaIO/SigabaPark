import Definitions.Def_Foundations_ThresholdAuxiliaryKeys

/-! # Fix auxiliary keys while leaving the base challenger random -/
namespace Foundations.ThresholdAuxiliaryKeys
open SigabaNeo Cslib Threshold GenericThresholdSig
open GenericThresholdDecC
open KeyAverage (hosted hit alive)
open ThresholdOracleProjection (observe)

theorem fixed_signature (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (B : ℕ) (law : Laws p b S I B) (lens : b.msgLens=p.msgLens)
    (A : Machine 2) (j : Fin p.n) :
    let μ := Signature.keyGen b S
    ∃ x ∈ (sample μ j.val (p.n-j.val-1)).support,
      prob (SecurityTrace.experiment p I A) (SecurityTrace.good p b S B (j.val+1)) ≤
        prob (μ.bind (Adaptive.embeddedWin p b S B j A x.1 x.2)) (·=true) := by
  classical
  intro μ
  have finite := finite_keys μ (S.machine Signature.Alg.keyGen).time (fun _ => HashSignM.len_keys_le b S)
  obtain ⟨x,hx,win⟩ := fix_win (sample μ j.val (p.n-j.val-1)) (finite_sample μ finite _ _)
    (fun z => μ.bind (Adaptive.embeddedWin p b S B j A z.1 z.2))
  refine ⟨x,hx,?_⟩
  rw [bind,← Adaptive.key_average p b S I B law lens A j] at win
  simpa only [prob,PMF.toOuterMeasure_map_apply,Set.preimage,Set.mem_setOf_eq,decide_eq_true_eq] using win

private theorem get_other (x : Pair) (z z' : Key) (i : ℕ) (hi : i≠x.1.length) :
    (x.1++z::x.2).getD i ([],[])=(x.1++z'::x.2).getD i ([],[]) := by
  by_cases h : i < x.1.length
  · simp only [List.getD_append _ _ _ _ h]
  · have hl := Nat.le_of_not_gt h
    rw [List.getD_append_right _ _ _ _ hl,List.getD_append_right _ _ _ _ hl]
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show i-x.1.length≠0 by omega)
    rw [hn];rfl

/-- The reduction inputs are its two fixed key lists, the host's public key, and its two oracle ports. -/
noncomputable def decryption {τ : Type} (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (outer : Bool) (A : Machine 3)
    (x : Pair) (vk : Word) (O : GenericThresholdDecC.Adaptive.Host τ) (initial : τ) :=
  let raw := fun i : Fin p.n => ((x.1++(([],[]) : Key)::x.2).getD i.val ([],[])).2
  let hide := SecurityTrace.hidden j
  let ids := hide (fun i => GenericThresholdDec.serverKey i.val (raw i))
  let pk := GenericThresholdSig.Adaptive.publicView x.1 x.2 vk
  (A.runWith (GenericThresholdDecC.Adaptive.handler p b S E k j pk (encodeTuple (List.ofFn ids)) (hide raw) outer O)
    (ThresholdDec.paramsWord p) ((.fresh,[]),initial)).map (fun r => decide (r.1=[true]) &&
      match r.2.1.1 with | .active _ => true | _ => false)

theorem dec_target (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (outer bit : Bool) (A : Machine 3)
    (x : Pair) (hp : x.1.length=j.val) (hs : x.2.length=p.n-j.val-1) (z : Key) :
    hosted p b S E k j outer bit (x.1++z::x.2) A =
      decryption p b S E k j outer A x z.1 (PKE.ccaOracle b E false bit z.1 z.2) [] := by
  let keys := x.1++z::x.2
  let fake := x.1++(([],[]) : Key)::x.2
  have eq (i : Fin p.n) (hi : i≠j) : keys.getD i.val ([],[])=fake.getD i.val ([],[]) :=
    get_other x z _ i.val (fun h => hi (Fin.ext (h.trans hp)))
  have mask (f : Fin p.n → Key → Word) :
      SecurityTrace.hidden j (fun i => f i (keys.getD i.val ([],[]))) =
      SecurityTrace.hidden j (fun i => f i (fake.getD i.val ([],[]))) := by
    funext i;by_cases hi : i=j <;> simp only [SecurityTrace.hidden,hi,ite_true,ite_false]
    exact congrArg (f i) (eq i hi)
  have target : keys.getD j.val ([],[])=z := by
    rw [show keys=x.1++z::x.2 from rfl,List.getD_append_right _ _ _ _ hp.le,hp,Nat.sub_self];rfl
  have pk : (GenericThresholdDec.pack keys).1=GenericThresholdSig.Adaptive.publicView x.1 x.2 z.1 := by
    simp [GenericThresholdDec.pack,keys,GenericThresholdSig.Adaptive.publicView]
  have pv : share p.n (GenericThresholdDec.pack keys).1 (j.val+1)=z.1 := by
    have len : (keys.map Prod.fst).length=p.n := by simp [keys,hp,hs];omega
    unfold share
    rw [show (GenericThresholdDec.pack keys).1=encodeTuple (keys.map Prod.fst) from rfl,show decodeTuple p.n (encodeTuple (keys.map Prod.fst)) = _ from len ▸ decodeTuple_encodeTuple (keys.map Prod.fst)]
    simp [keys,List.getD_eq_getElem?_getD,List.getElem?_append_right,hp]
  unfold hosted decryption
  change (A.runWith (GenericThresholdDecC.Adaptive.handler _ _ _ _ _ _ (GenericThresholdDec.pack keys).1 _ _ _
    (PKE.ccaOracle b E false bit (share p.n (GenericThresholdDec.pack keys).1 (j.val+1)) (keys.getD j.val ([],[])).2)) _ _).map _ = _
  rw [pv,pk,target,mask (fun i k => GenericThresholdDec.serverKey i.val k.2),mask (fun _ k => k.2)]
  dsimp only
  congr 1
  funext y
  rcases y with ⟨out,⟨⟨mode,cl⟩,log⟩⟩
  cases mode <;> simp [hit,observe,alive]

noncomputable def decGame (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (outer : Bool) (A : Machine 3) (x : Pair) (bit : Bool) :=
  (PKE.keyGen b E).bind (fun z => decryption p b S E k j outer A x z.1 (PKE.ccaOracle b E false bit z.1 z.2) [])

theorem fixed_decryption (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (outer : Bool) (A : Machine 3)
    (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp p) S (ThresholdDec.IsMsg p) k)
    (legal : GenericThresholdDecC.Adaptive.Domain p b S) (hc : PKE.Correct b E) :
    ∃ x ∈ (sample (PKE.keyGen b E) j.val (p.n-j.val-1)).support,
      |Hybrid.chance p b S E k A outer j - Hybrid.chance p b S E k A outer (j.val+1)| ≤
      |prob (decGame p b S E k j outer A x false) (·=true)-prob (decGame p b S E k j outer A x true) (·=true)| := by
  let μ := PKE.keyGen b E
  let aux := sample μ j.val (p.n-j.val-1)
  have e (bit : Bool) : (iid μ p.n).bind (fun ks => hosted p b S E k j outer bit ks A) =
      aux.bind (fun x => decGame p b S E k j outer A x bit) := by
    have hi := SecurityTrace.split_iid μ j.val (p.n-j.val-1)
    rw [show j.val+1+(p.n-j.val-1)=p.n by omega] at hi
    unfold aux
    rw [hi,bind]
    simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
    rw [PMF.bind_comm μ (iid μ j.val)]
    apply Probability.PMF.bind_congr_on_support
    intro pre hpre
    rw [PMF.bind_comm μ (iid μ (p.n-j.val-1))]
    apply Probability.PMF.bind_congr_on_support
    intro post hpost
    apply congrArg
    funext z
    exact dec_target p b S E k j outer bit A (pre,post) (iid_support _ _ _ hpre).1 (iid_support _ _ _ hpost).1 z
  rw [KeyAverage.gap_hosted p b S E k j outer A width legal hc]
  dsimp only
  rw [e false,e true]
  exact fix_gap aux (finite_sample μ (finite_keys μ (PKE.cost E) (fun _ => GenericThresholdDec.Bounds.keys_le b E)) _ _) _ _

end Foundations.ThresholdAuxiliaryKeys
