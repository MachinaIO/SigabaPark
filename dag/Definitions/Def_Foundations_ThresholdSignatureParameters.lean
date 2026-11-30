import Definitions.Def_Foundations_ThresholdSignatureDriver
import Definitions.Def_Foundations_ThresholdHostTransfer

/-! # Instantiating the ordinary signing machine for each supported auxiliary key tuple -/
namespace Foundations.ThresholdSignatureParameters
open SigabaNeo Cslib Turing GenericThresholdSig
open GenericThresholdSig.IndexScan (indices)
open ThresholdSignaturePorts (Data)
open ThresholdAuxiliaryKeys (Pair)
abbrev Word := List Bool

theorem key_width (b : Signature.Params) (S : Impl Signature.sig) (k : Key) (hk : k∈(Signature.keyGen b S).support) :
    k.1.length≤Signature.cost S ∧ k.2.length≤Signature.cost S := by
  have e : Signature.keyGen b S = ((S.machine Signature.Alg.keyGen).run (encodeTuple [Signature.paramsWord b])).map
      GenericThresholdDec.KeyLoop.readKey := by simp only [Signature.keyGen,out2,Impl.run,PMF.map_comp];rfl
  rw [e,PMF.mem_support_map_iff] at hk
  obtain ⟨w,hw,rfl⟩ := hk
  have h := KeyGenTape.length_read w
  have time := MLoop.length_le_time_of_mem_run _ _ _ hw
  unfold Signature.cost;omega

theorem sign_width (b : Signature.Params) (S : Impl Signature.sig) (sk q : Word) (u : Adaptive.Log) (y : Word × Adaptive.Log)
    (hy : y∈(Signature.signOracle b S none sk (0,q) u).support) : y.1.length≤Signature.cost S := by
  unfold Signature.signOracle at hy
  split at hy
  · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact SignTape.width _ _ _ _ _ hw
  · rw [PMF.mem_support_pure_iff] at hy;subst y;simp

def before (x : Pair) := encodeTuple (x.1.map Prod.fst)
def afterKey (x : Pair) := encodeTuple (x.2.map Prod.fst)
def hostCap (b : Signature.Params) (S : Impl Signature.sig) := 2*(Signature.paramsWord b).length+2*Signature.cost S+2
def pubCap (x : Pair) (S : Impl Signature.sig) := (before x).length+(2*Signature.cost S+1)+(afterKey x).length
def answerCap (S : Impl Signature.sig) (A : Machine 2) := 2*(A.time+1)+2*Signature.cost S+2
noncomputable def T (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) (A : Machine 2) :=
  (ThresholdOracleDriver.driver A (ThresholdSig.paramsWord p) (hostCap b S) (answerCap S A)).time

noncomputable def make (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (A : Machine 2) (j : Fin p.n) (l r : List ℕ) (x : Pair) : Data where
  p := p
  b := b
  signer := S
  j := j
  left := l
  right := r
  shares := Adaptive.auxiliarySecrets x.1 x.2
  before := before x
  afterKey := afterKey x
  viewBound := 2*Signature.cost S+1
  outputTime := A.time
  T := T p b S A
  B := 2*pubCap x S+2*T p b S A+3+p.n*(2*Signature.cost S+1)+hostCap b S+A.time+Signature.cost S+2

theorem fits (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (A : Machine 2) (j : Fin p.n) (l r : List ℕ) (x : Pair)
    (order : indices p.n=l++(j.val+1)::r)
    (supp : x∈(ThresholdAuxiliaryKeys.sample (Signature.keyGen b S) j.val (p.n-j.val-1)).support) :
    (make p b S A j l r x).Fits := by
  let D := make p b S A j l r x
  obtain ⟨hl,hr⟩ := (ThresholdAuxiliaryKeys.valid ..).mp supp
  obtain ⟨llen,lkeys⟩ := iid_support _ _ _ hl
  obtain ⟨rlen,rkeys⟩ := iid_support _ _ _ hr
  let ks := x.1.map Prod.snd ++ [] :: x.2.map Prod.snd
  have len : ks.length=p.n := by simp [ks,llen,rlen];omega
  have kw : ∀ w∈ks,w.length≤Signature.cost S := by
    intro w hw
    simp only [ks,List.mem_append,List.mem_cons,List.mem_map] at hw
    rcases hw with ⟨k,hk,rfl⟩|rfl|⟨k,hk,rfl⟩
    · exact (key_width _ _ _ (lkeys _ hk)).2
    · simp
    · exact (key_width _ _ _ (rkeys _ hk)).2
  have allKeys (i : ℕ) : (D.key i).length≤Signature.cost S := by
    change ((decodeTuple p.n (encodeTuple ks)).getD (i-1) []).length≤_
    rw [show decodeTuple p.n (encodeTuple ks)=ks from len ▸ decodeTuple_encodeTuple ks,List.getD_eq_getElem?_getD]
    by_cases h : i-1<ks.length
    · simpa [List.getElem?_eq_getElem h] using kw _ (List.getElem_mem h)
    · have he : ks[i-1]?=none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt h)
      rw [he];exact Nat.zero_le _
  have nd : (l++(j.val+1)::r).Nodup := order ▸ Finset.sort_nodup ..
  rw [List.nodup_append] at nd
  refine ⟨?_,?_,?_,?_,?_,order,(fun hj => nd.2.2 (j.val+1) hj (j.val+1) (List.mem_cons_self ..) rfl),(List.nodup_cons.mp nd.2.1).1,
    (fun i _ => allKeys i),?_,?_⟩
  all_goals try (simp only [Data.pkBound,make,hostCap,pubCap];omega)
  intro f hf
  obtain ⟨sk,hsk,rfl⟩ := List.mem_map.mp hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hsk
  have h := allKeys i
  change (encodeTuple [Signature.paramsWord b,D.key i]).length≤D.B
  simp only [SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,List.length_append,
    List.length_nil,MultiTapeTM.length_frame]
  change _ ≤ 2*pubCap x S+2*T p b S A+3+p.n*(2*Signature.cost S+1)+hostCap b S+A.time+Signature.cost S+2
  unfold hostCap;omega

theorem supported_run (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (A : Machine 2) (j : Fin p.n) (l r : List ℕ) (x : Pair) (order : indices p.n=l++(j.val+1)::r)
    (supp : x∈(ThresholdAuxiliaryKeys.sample (Signature.keyGen b S) j.val (p.n-j.val-1)).support)
    (z : Key) (hz : z∈(Signature.keyGen b S).support) :
    let D := make p b S A j l r x
    (D.machine A (hostCap b S)).runWith (Signature.signOracle b S none z.2)
      (encodeTuple [Signature.paramsWord b,z.1]) [] =
    (Adaptive.execute p b S j A x z.1 (Signature.signOracle b S none z.2) []).map
      (fun r => (Adaptive.submission p (Signature.cost S) (j.val+1) r.1,r.2.2)) := by
  intro D
  have fit := fits p b S A j l r x order supp
  have hw := (key_width _ _ _ hz).1
  have hx : (encodeTuple [Signature.paramsWord b,z.1]).length≤hostCap b S := by
    simp [hostCap,GGM.length_encodeTuple'];omega
  have pk := ThresholdSessionInit.supported (Signature.paramsWord b) z.1 x.1 x.2 (2*Signature.cost S+1)
    (by simp [MultiTapeTM.length_frame];omega)
  change D.pk (encodeTuple [Signature.paramsWord b,z.1])=_ at pk
  rw [D.run _ A _ fit (le_refl _) (fun q u y hy => (sign_width b S z.2 q u y hy).trans fit.signer) _ hx [],pk]
  unfold Adaptive.execute
  rw [←PMF.bind_pure_comp,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  have small := A.machine.length_output_runOracle_le _ A.time _ y.1 (Adaptive.Mode.fresh,([] : Adaptive.Log)) y.2 hy
  simp [D,Data.submit,make,List.take_of_length_le (show y.1.length≤A.time+1 by omega)]

end Foundations.ThresholdSignatureParameters
