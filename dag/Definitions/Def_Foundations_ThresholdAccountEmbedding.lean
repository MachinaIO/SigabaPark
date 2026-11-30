import Definitions.Def_Foundations_ThresholdAccountGame
import Definitions.Def_Foundations_ThresholdAuxiliaryKeys

/-! Embed the ordinary verification key at the designated victim and disclose every
other signing key. The simulator forwards all signing queries to the ordinary
oracle; the ordinary challenger supplies the log used in the freshness check. -/
namespace Foundations.ThresholdAccountEmbedding
open SigabaNeo Cslib Threshold GenericThresholdSig ThresholdAccountGame
open GenericThresholdSig.SecurityTrace (extract)
open ThresholdAuxiliaryKeys (Pair)
abbrev Log := List (W × W)
def used (l : Log) := (l.map Prod.fst).toFinset

def forged (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (j : ℕ) (pk : W) (r : W × Log) := ∃ m w v,decodeArgs 2 r.1=some [m,w] ∧
      Signature.IsMsg b m ∧ m∉r.2.map Prod.fst ∧ extract p.n p.t (Signature.cost S) j w=some v ∧ ok b S pk m v

open Classical in
noncomputable def ordinary (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (j : Fin p.n) (A : Machine 1) (x : Pair) (key : Key) :=
  let wire := input p (j.val+1) (pack (x.1++(key.1,[])::x.2))
  (A.runWith (Signature.signOracle b S none key.2) wire []).map fun r =>
    decide (forged p b S (j.val+1) key.1 r)

private theorem get_other (x : Pair) (z z' : Key) (i : ℕ) (hi : i≠x.1.length) :
    (x.1++z::x.2).getD i ([],[])=(x.1++z'::x.2).getD i ([],[]) := by
  by_cases h : i < x.1.length
  · simp only [List.getD_append _ _ _ _ h]
  · have hl := Nat.le_of_not_gt h
    rw [List.getD_append_right _ _ _ _ hl,List.getD_append_right _ _ _ _ hl]
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show i-x.1.length≠0 by omega)
    rw [hn];rfl

theorem embed (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (law : Laws p b S I (Signature.cost S)) (lens : b.msgLens=p.msgLens)
    (j : Fin p.n) (A : Machine 1) (x : Pair) (hp : x.1.length=j.val) (ht : x.2.length=p.n-j.val-1)
    (key : Key) (hk : key∈(Signature.keyGen b S).support) :
    let k := pack (x.1++key::x.2)
    (A.runWith (ask p I (j.val+1) k) (input p (j.val+1) k) ∅).map (fun r =>
      @decide (fresh p b S (j.val+1) k.1 r) (Classical.propDecidable _)) = ordinary p b S j A x key := by
  classical
  intro k
  let ks := x.1++key::x.2
  let fake := x.1++(key.1,([] : W))::x.2
  have len (z : Key) : (x.1++z::x.2).length=p.n := by simp [hp,ht];omega
  have part (z : Key) (f : Key → W) (i : ℕ) (hi : i<p.n) :
      share p.n (encodeTuple ((x.1++z::x.2).map f)) (i+1)=f ((x.1++z::x.2).getD i ([],[])) := by
    have hlen : ((x.1++z::x.2).map f).length=p.n := by rw [List.length_map,len]
    unfold share
    rw [show decodeTuple p.n (encodeTuple ((x.1++z::x.2).map f))=_ from hlen ▸ decodeTuple_encodeTuple _]
    simp only [Nat.add_sub_cancel,List.getD_eq_getElem _ _ (hi.trans_eq (len z).symm),List.getD_eq_getElem _ _ (hi.trans_eq hlen.symm),List.getElem_map]
  have atj : ks.getD j.val ([],[])=key := by
    rw [show ks=x.1++key::x.2 from rfl,List.getD_append_right _ _ _ _ hp.le,hp,Nat.sub_self];rfl
  have sk : share p.n k.2.2 (j.val+1)=key.2 := (part key Prod.snd j.val j.isLt).trans (congrArg Prod.snd atj)
  have pk : share p.n k.1 (j.val+1)=key.1 := (part key Prod.fst j.val j.isLt).trans (congrArg Prod.fst atj)
  have visible : input p (j.val+1) k=input p (j.val+1) (pack fake) := by
    have eqpk : k.1=(pack fake).1 := by simp [k,fake,pack]
    have eqs : sharesAt p.n k.2.2 ((Finset.Icc 1 p.n).erase (j.val+1)) =
        sharesAt p.n (pack fake).2.2 ((Finset.Icc 1 p.n).erase (j.val+1)) := by
      unfold sharesAt;apply List.map_congr_left
      intro i hi
      have mem : i∈(Finset.Icc 1 p.n).erase (j.val+1) := by simpa using hi
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp mem
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hmem
      obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
      exact (part key Prod.snd v (by omega)).trans ((congrArg Prod.snd (get_other x key (key.1,[]) v (by omega))).trans
        (part (key.1,[]) Prod.snd v (by omega)).symm)
    simp only [input,eqs,eqpk,show k.2.1=(pack fake).2.1 from eqpk]
  let O := Signature.signOracle b S none key.2
  have step (q : Fin 1 × W) (s : Log) : ask p I (j.val+1) k q (used s) =
      (O q s).map (fun r => (r.1,used r.2)) := by
    have msg : Signature.IsMsg b q.2 ↔ ThresholdSig.IsMsg p q.2 := by simp [Signature.IsMsg,ThresholdSig.IsMsg,lens]
    by_cases hm : ThresholdSig.IsMsg p q.2
    · simp [O,ask,Signature.signOracle,msg,hm,sk,law.sign key hk _ hm,PMF.map_comp,Function.comp_def,used]
    · simp [O,ask,Signature.signOracle,msg,hm,used]
  have run := Relay.runWith_stateMap O (ask p I (j.val+1) k) used step (A.machine.runOracle A.time (input p (j.val+1) k)) []
  change A.runWith _ _ ∅=(A.runWith O (input p (j.val+1) k) []).map _ at run
  rw [run,PMF.map_comp,visible]
  unfold ordinary
  congr 1
  funext r
  simp [Function.comp_def,fresh,forged,used,Signature.IsMsg,ThresholdSig.IsMsg,lens,pk]

theorem reduction (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (law : Laws p b S I (Signature.cost S)) (lens : b.msgLens=p.msgLens)
    (j : Fin p.n) (A : Machine 1) :
    let μ := Signature.keyGen b S
    ∃ x∈(ThresholdAuxiliaryKeys.sample μ j.val (p.n-j.val-1)).support,
      prob (ThresholdSigVariants.frameGame (ThresholdAccountTrace.machine (VerifyTape.maxInput p b S))
        p I (j.val+1) A) (·=true) ≤ prob (μ.bind (ordinary p b S j A x)) (·=true) := by
  classical
  intro μ
  let aux := ThresholdAuxiliaryKeys.sample μ j.val (p.n-j.val-1)
  have e : extracted p b S I (j.val+1) A=aux.bind (fun x => μ.bind (ordinary p b S j A x)) := by
    unfold extracted
    rw [law.gen,PMF.bind_map]
    have eq := SecurityTrace.split_iid μ j.val (p.n-j.val-1)
    rw [show j.val+1+(p.n-j.val-1)=p.n by omega] at eq
    change (iid μ p.n).bind _ = _
    rw [eq,PMF.bind_bind,ThresholdAuxiliaryKeys.bind]
    simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
    rw [PMF.bind_comm μ (iid μ j.val)]
    apply Probability.PMF.bind_congr_on_support
    intro pre hpre
    rw [PMF.bind_comm μ (iid μ (p.n-j.val-1))]
    apply Probability.PMF.bind_congr_on_support
    intro post hpost
    apply Probability.PMF.bind_congr_on_support
    intro key hk
    exact embed p b S I law lens j A (pre,post) (iid_support _ _ _ hpre).1 (iid_support _ _ _ hpost).1 key hk
  have fin := ThresholdAuxiliaryKeys.finite_keys μ (S.machine Signature.Alg.keyGen).time (fun _ => HashSignM.len_keys_le b S)
  obtain ⟨x,hx,h⟩ := ThresholdAuxiliaryKeys.fix_win aux (ThresholdAuxiliaryKeys.finite_sample μ fin _ _)
    (fun x => μ.bind (ordinary p b S j A x))
  refine ⟨x,hx,le_trans ?_ h⟩
  rw [← e]
  have raw := bounded p b S I law (j.val+1) A
  unfold prob
  rw [show {a : Bool | (fun x => x=true) a}=({true} : Set Bool) from rfl]
  rw [PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_apply_singleton]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) raw

end Foundations.ThresholdAccountEmbedding
