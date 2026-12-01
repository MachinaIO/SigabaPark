import Definitions.Def_Foundations_AKETicketCPA
import Definitions.Def_Foundations_HashExtensionCost

/-! # Concrete CPA cost of repeated dummy-ticket ciphertexts
The two-query native comparison machine runs directly against Game 5.2.
Perfect decryption correctness separates the supports for distinct plaintexts,
so the distinguishing gap is the exact honest-key repetition probability.
-/
namespace Foundations.AKETicketCollision
open SigabaNeo Cslib AKEPartner

noncomputable def pairs (p : Cipher.Params) (I : Impl Cipher.sig) (x y : W) :=
  (uniformWord p.keyLen).bind fun k => (Cipher.enc p I k x).bind fun c =>
    (Cipher.enc p I k y).map fun d => (c,d)

noncomputable def test (I : Impl Cipher.sig) (x y : W) :=
  HashExtensionProbe.machine (encodeTuple [x,y]) (encodeTuple [x,x]) (I.machine Cipher.Alg.enc).time

theorem game (p : Cipher.Params) (I : Impl Cipher.sig) (x y : W)
    (hx : Cipher.IsMsg p x) (hy : Cipher.IsMsg p y) (len : x.length=y.length) (b : Bool) :
    CPACipher.cpaExp p (Cipher.enc p I) b (test I x y)=
      (pairs p I (if b then y else x) x).map (fun z => ([decide (z.1=z.2)],())) := by
  have parse (a c : W) : decodeArgs 2 (encodeTuple [a,c])=some [a,c] := CPACipher.decodeArgs_encodeTuple [a,c]
  unfold CPACipher.cpaExp test pairs
  rw [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k _
  simp only [HashExtensionProbe.driver_law,CPACipher.cpaOracle,CPACipher.lorPair,parse,hx,hy,len,and_self,
    ite_true,ite_self,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  apply Probability.PMF.map_congr_on_support
  intro d hd
  simp [List.take_of_length_le (ElGamalR.length_out1_le I Cipher.Alg.enc _ _ c hc),
    List.take_of_length_le (ElGamalR.length_out1_le I Cipher.Alg.enc _ _ d hd)]

theorem separate (p : Cipher.Params) (I : Impl Cipher.sig) (correct : Cipher.Correct p I)
    (k x y c : W) (hk : k.length=p.keyLen) (hx : Cipher.IsMsg p x) (hy : Cipher.IsMsg p y)
    (hc : c∈(Cipher.enc p I k x).support) (hd : c∈(Cipher.enc p I k y).support) : x=y := by
  obtain ⟨m,hm⟩ := (Cipher.dec p I k c).support_nonempty
  have eq (v : W) (hv : Cipher.IsMsg p v) (h : c∈(Cipher.enc p I k v).support) : m=v := by
    have hs : m∈(Cipher.decryptLaw p I k v).support := (PMF.mem_support_bind_iff ..).mpr ⟨c,h,hm⟩
    rwa [(PMF.apply_eq_one_iff ..).mp (correct k v hk hv),Set.mem_singleton_iff] at hs
  exact (eq x hx hc).symm.trans (eq y hy hd)

theorem bound (p : Cipher.Params) (I : Impl Cipher.sig) (x y : W)
    (correct : Cipher.Correct p I) (secure : CPACipher.CPASecure p I)
    (hx : Cipher.IsMsg p x) (hy : Cipher.IsMsg p y) (len : x.length=y.length) (diff : x≠y) :
    (2:ℝ)^p.secBits*(prob (pairs p I x x) (fun z => z.1=z.2))^2 ≤
      (HashExtensionProbe.budget (4*x.length+2) (I.machine Cipher.Alg.enc).time : ℕ) := by
  have zero : (pairs p I y x).toOuterMeasure {z | z.1=z.2}=0 := by
    apply (PMF.toOuterMeasure_apply_eq_zero_iff ..).mpr
    apply Set.disjoint_left.mpr
    intro z hz eq
    obtain ⟨k,hk,h⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨c,hc,h⟩ := (PMF.mem_support_bind_iff ..).mp h
    obtain ⟨d,hd,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    change c=d at eq
    subst d
    exact diff (separate p I correct k x y c (BitString.length_of_mem_support_uniformList hk) hx hy hd hc)
  have bit (b : Bool) : outputsOne (CPACipher.cpaExp p (Cipher.enc p I) b (test I x y))=
      prob (pairs p I (if b then y else x) x) (fun z => z.1=z.2) := by
    rw [game p I x y hx hy len b]
    simp [outputsOne,prob,PMF.toOuterMeasure_map_apply,Set.preimage]
  have h := secure (test I x y)
  unfold IndistBits at h
  rw [bit false,bit true] at h
  simp only [Bool.false_eq_true,ite_false,ite_true,prob,zero,ENNReal.toReal_zero,sub_zero] at h
  apply h.trans
  exact_mod_cast HashExtensionProbe.estimate _ _ _ (4*x.length+2) (by simp [GGM.length_encodeTuple',←len];omega)
    (by simp [GGM.length_encodeTuple'];omega)

end Foundations.AKETicketCollision
