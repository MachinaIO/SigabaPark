import Definitions.Def_Foundations_ThresholdGapSmallView
import Definitions.Def_Foundations_ThresholdAuxiliaryKeys

/-! The PKE embedding samples the non-target keys independently. It inserts
only the ordinary public key into the simulated public key vector; the
unknown ordinary secret key is used only by the external challenger. -/
namespace Foundations.ThresholdGapPKEKeys
open SigabaNeo Cslib Threshold ThresholdGapRoster ThresholdGapPKEPort ThresholdGapPKEEmbedding
open GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
open GenericThresholdSig (Key iid iid_support)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

def pub (ks : List Key) := encodeTuple (ks.map Prod.fst)
def sec (ks : List Key) (i : Fin p.n) := (ks.getD i.val ([],[])).2

def view (L : Finset (Fin p.n)) (ks : List Key) := encodeTuple [pub ks,encodeTuple (List.ofFn
  (fun i : Fin p.n => if i∈L then sec p ks i else []))]
abbrev Adversary (n : ℕ) := Word → Word → Program n Word Word Word Bool

noncomputable def game (k cut : ℕ) (J L : Finset (Fin p.n)) (m d : Word)
    (A : Adversary p.n) :=
  (iid (PKE.keyGen b E) p.n).bind fun ks =>
    hybrid p b S E k cut J L (pub ks) m d (sec p ks) (A (view p L ks))

noncomputable def keyProgram : ProbComp Key :=
  (fun raw => let a := decodeTuple (PKE.sig PKE.Alg.keyGen).outputs.length raw
              (a.getD 0 [],a.getD 1 [])) <$>
    algorithm (E.machine PKE.Alg.keyGen) (encodeTuple [PKE.paramsWord b])

theorem keyLaw : ProbComp.eval (keyProgram b E)=PKE.keyGen b E := by
  simp only [keyProgram,ProbComp.eval_map,PKE.keyGen,out2,Impl.run,PMF.map_comp];rfl

def listDraw (μ : ProbComp Key) : ℕ → ProbComp (List Key)
  | 0 => pure []
  | n+1 => do let x ← μ;List.cons x <$> listDraw μ n

theorem draw_law (μ : ProbComp Key) (n : ℕ) : ProbComp.eval (listDraw μ n)=iid (ProbComp.eval μ) n := by
  induction n with
  | zero => simp [listDraw,iid,ProbComp.eval_pure]
  | succ n ih => simp [listDraw,iid,ProbComp.eval_bind,ProbComp.eval_map,ih]

noncomputable def reducer (k : ℕ) (j : Fin p.n) (J L : Finset (Fin p.n)) (m d : Word)
    (A : Adversary p.n) (pk : Word) : ProbOracleComp Base Bool := do
  let pre ← ProbOracleComp.sample (listDraw (keyProgram b E) j.val)
  let post ← ProbOracleComp.sample (listDraw (keyProgram b E) (p.n-j.val-1))
  let visible := pre++(pk,[])::post
  attack p b S E k j J L (pub visible) m d (sec p visible) (A (view p L visible))

noncomputable def ordinary (k : ℕ) (j : Fin p.n) (J L : Finset (Fin p.n)) (m d : Word)
    (A : Adversary p.n) (bit : Bool) :=
  (PKE.keyGen b E).bind fun key => (ProbOracleComp.runWith (PKE.ccaOracle b E false bit key.1 key.2)
    (reducer p b S E k j J L m d A key.1) []).map Prod.fst

theorem key_views (j : Fin p.n) (J L : Finset (Fin p.n)) (hj : j∉J) (sub : L⊆J)
    (pre post : List Key) (key : Key) (hpre : pre.length=j.val) (hpos : post.length=p.n-j.val-1) :
    let ks := pre++key::post
    let fake := pre++(key.1,([]:Word))::post
    share p.n (pub ks) (j+1)=key.1 ∧ sec p ks j=key.2 ∧ pub fake=pub ks ∧
    (∀ i,i≠j → sec p fake i=sec p ks i) ∧ view p L fake=view p L ks := by
  let ks := pre++key::post
  let fake := pre++(key.1,([]:Word))::post
  have len : ks.length=p.n := by simp [ks,hpre,hpos];omega
  have mid : ks.getD j.val ([],[])=key := by
    rw [show ks=pre++key::post from rfl,List.getD_append_right _ _ _ _ hpre.le,hpre,Nat.sub_self];rfl
  have sk : sec p ks j=key.2 := congrArg Prod.snd mid
  have pk : share p.n (pub ks) (j+1)=key.1 := by
    unfold share pub
    rw [show decodeTuple p.n (encodeTuple (ks.map Prod.fst))=ks.map Prod.fst from
      (show (ks.map Prod.fst).length=p.n by simpa using len) ▸ decodeTuple_encodeTuple _]
    rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ (by simpa [len] using j.isLt),List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by simpa [len] using j.isLt)] at mid
    exact congrArg Prod.fst mid
  have pubEq : pub fake=pub ks := by simp [pub,fake,ks]
  have agree (i : Fin p.n) (ne : i≠j) : sec p fake i=sec p ks i := by
    unfold sec
    have ni : i.val≠pre.length := fun h => ne (Fin.ext (h.trans hpre))
    dsimp only [fake,ks]
    by_cases lt : i.val<pre.length
    · rw [List.getD_append _ _ _ _ lt,List.getD_append _ _ _ _ lt]
    · have hle : pre.length ≤ i.val := by omega
      rw [List.getD_append_right _ _ _ _ hle,List.getD_append_right _ _ _ _ hle]
      obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (show i.val-pre.length≠0 by omega)
      rw [hu];rfl
  have visible : view p L fake=view p L ks := by
    have e : (fun i : Fin p.n => if i∈L then sec p fake i else [])=(fun i => if i∈L then sec p ks i else []) := by
      funext i;by_cases hi : i∈L
      · simp [hi,agree i (fun e => hj (e ▸ sub hi))]
      · simp [hi]
    simp only [view,pubEq,e]
  exact ⟨pk,sk,pubEq,agree,visible⟩

theorem embedding (k : ℕ) (j : Fin p.n) (J L : Finset (Fin p.n)) (hj : j∉J) (sub : L⊆J) (m d : Word)
    (A : Adversary p.n) (bit : Bool) (hc : PKE.Correct b E)
    (hm : ThresholdDec.IsMsg p m) (hd : ThresholdDec.IsAD p d)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (leg : Domain p b S) :
    ordinary p b S E k j J L m d A bit=game p b S E k (if bit then j.val+1 else j.val) J L m d A := by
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
  have hpre := (iid_support μ _ _ hp).1
  have hpos := (iid_support μ _ _ hpost).1
  obtain ⟨pk,sk,pubEq,agree,visible⟩ := key_views p j J L hj sub pre post key hpre hpos
  change share p.n (pub ks) (j+1)=key.1 at pk
  change sec p ks j=key.2 at sk
  change pub fake=pub ks at pubEq
  change view p L fake=view p L ks at visible
  have result := adjacent p b S E k j J L hj (pub ks) m d (sec p ks) (sec p fake) agree (A (view p L ks)) bit hc
    (by rwa [pk,sk]) hm hd width leg
  rw [pk,sk] at result
  change (ProbOracleComp.runWith _ (attack _ _ _ _ _ _ _ _ (pub fake) _ _ (sec p fake) (A (view p L fake))) []).map _=_
  rw [visible,pubEq]
  exact result

end Foundations.ThresholdGapPKEKeys
