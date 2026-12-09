import Definitions.Def_Foundations_ThresholdGapPKEBound

/-! A two-stage gap-CCA distinguisher. Before choosing its messages, tag,
and continuation it may make arbitrary adaptive partial-decryption queries.
The ordinary challenger sees decryption calls only up to that point. -/
namespace Foundations.ThresholdGapChosen
open SigabaNeo Cslib Threshold ThresholdGapRoster ThresholdGapPKEPort ThresholdGapPKEEmbedding
open ThresholdGapPKEKeys (pub sec view keyProgram listDraw keyLaw draw_law key_views)
open GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
open GenericThresholdSig (Key iid iid_support)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

structure Choice (p : ThresholdDec.Params) where
  msg : Bool → Word
  tag : Word
  legalMsg : ∀ bit,ThresholdDec.IsMsg p (msg bit)
  legalAD : ThresholdDec.IsAD p tag
  after : Word → Program p.n Word Word Word Bool

abbrev Policy (p : ThresholdDec.Params) := Word → Program p.n Word Word Word (Choice p)

noncomputable def before (j : Fin p.n) (sk : Fin p.n → Word) (z : Q p.n Word Word) : ProbOracleComp Base Word :=
  if z.1=j then (GenericThresholdDec.untag z.2.2) <$> ProbOracleComp.query (spec:=Base) (PKE.decOp,z.2.1)
  else ProbOracleComp.sample (localDec b E (sk z.1) z.2.1 z.2.2)

noncomputable def pick (sk : Fin p.n → Word) (A : Program p.n Word Word Word (Choice p)) :=
  ProbOracleComp.runWith (fun z (_ : Unit) => (actual b E sk z).map (fun a => (a,()))) A ()

theorem pick_law (j : Fin p.n) (pk : Word) (sk others : Fin p.n → Word) (eq : ∀ i,i≠j → others i=sk i)
    (A : Program p.n Word Word Word (Choice p)) (bit : Bool) (hc : PKE.Correct b E)
    (hk : (pk,sk j)∈(PKE.keyGen b E).support) :
    ProbOracleComp.runWith (PKE.ccaOracle b E false bit pk (sk j)) (ProbOracleComp.simulate (before p b E j others) A) [] =
    (pick p b E sk A).map (fun z => (z.1,([] : List Word))) := by
  rw [ProbOracleComp.runWith_simulate]
  symm
  apply ProbOracleComp.runWith_map_state _ _ (fun _ : Unit => ([] : List Word))
  intro z _
  rw [PMF.map_comp]
  by_cases hit : z.1=j
  · have law := target_law b E hc pk (sk j) z.2.1 z.2.2 hk bit [] (by intro _ _ h;simp at h) (by simp)
    simp only [targetDec,List.map_nil,List.not_mem_nil,ite_false] at law
    simp only [before,hit,ite_true,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,actual]
    rw [show Prod.map (GenericThresholdDec.untag z.2.2) (id : List Word → List Word)=(fun a => (GenericThresholdDec.untag z.2.2 a.1,a.2)) by funext a;cases a;rfl]
    simpa only [PMF.map_comp,Function.comp_def,Prod.map,id_eq] using law.symm
  · simp [before,hit,ProbOracleComp.runWith_sample,eval_dec,actual,eq _ hit,Function.comp_def]

noncomputable def game (k cut : ℕ) (J L : Finset (Fin p.n)) (side : Bool) (A : Policy p) :=
  (iid (PKE.keyGen b E) p.n).bind fun ks =>
    (pick p b E (sec p ks) (A (view p L ks))).bind fun u =>
      hybrid p b S E k cut J L (pub ks) (u.1.msg side) u.1.tag (sec p ks) u.1.after

noncomputable def reducer (k : ℕ) (j : Fin p.n) (J L : Finset (Fin p.n)) (side : Bool) (A : Policy p)
    (pk : Word) : ProbOracleComp Base Bool := do
  let pre ← ProbOracleComp.sample (listDraw (keyProgram b E) j.val)
  let post ← ProbOracleComp.sample (listDraw (keyProgram b E) (p.n-j.val-1))
  let ks := pre++(pk,[])::post
  let u ← ProbOracleComp.simulate (before p b E j (sec p ks)) (A (view p L ks))
  attack p b S E k j J L (pub ks) (u.msg side) u.tag (sec p ks) u.after

noncomputable def ordinary (k : ℕ) (j : Fin p.n) (J L : Finset (Fin p.n)) (side : Bool) (A : Policy p) (bit : Bool) :=
  (PKE.keyGen b E).bind fun key => (ProbOracleComp.runWith (PKE.ccaOracle b E false bit key.1 key.2)
    (reducer p b S E k j J L side A key.1) []).map Prod.fst

theorem embedding (k : ℕ) (j : Fin p.n) (J L : Finset (Fin p.n)) (hj : j∉J) (sub : L⊆J) (side : Bool)
    (A : Policy p) (bit : Bool) (hc : PKE.Correct b E)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (leg : Domain p b S) :
    ordinary p b S E k j J L side A bit=game p b S E k (if bit then j.val+1 else j.val) J L side A := by
  let μ := PKE.keyGen b E
  have split := GenericThresholdSig.SecurityTrace.split_iid μ j.val (p.n-j.val-1)
  rw [show j.val+1+(p.n-j.val-1)=p.n by omega] at split
  unfold ordinary reducer game
  simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind,draw_law,keyLaw]
  change (μ.bind _)=(iid μ p.n).bind _
  rw [split,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro key hk
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support
  intro pre hp
  apply Probability.PMF.bind_congr_on_support
  intro post hpost
  let ks := pre++key::post
  let fake := pre++(key.1,([]:Word))::post
  obtain ⟨pk,sk,pe,eq,ve⟩ := key_views p j J L hj sub pre post key (iid_support μ _ _ hp).1 (iid_support μ _ _ hpost).1
  change share p.n (pub ks) (j+1)=key.1 at pk
  change sec p ks j=key.2 at sk
  change pub fake=pub ks at pe
  change view p L fake=view p L ks at ve
  let O := PKE.ccaOracle b E false bit key.1 key.2
  change (ProbOracleComp.runWith O (ProbOracleComp.simulate (before p b E j (sec p fake)) (A (view p L fake)) >>=
    fun u => attack p b S E k j J L (pub fake) (u.msg side) u.tag (sec p fake) u.after) []).map Prod.fst=_
  have preLaw := pick_law p b E j key.1 (sec p ks) (sec p fake) eq (A (view p L ks)) bit hc (by rwa [sk])
  rw [sk] at preLaw
  rw [ve,pe,ProbOracleComp.runWith_bind,show ProbOracleComp.runWith O _ []=_ from preLaw,PMF.bind_map,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext z
  have h := adjacent p b S E k j J L hj (pub ks) (z.1.msg side) z.1.tag (sec p ks) (sec p fake) eq z.1.after
    bit hc (by rwa [pk,sk]) (z.1.legalMsg side) z.1.legalAD width leg
  rwa [pk,sk] at h

end Foundations.ThresholdGapChosen
