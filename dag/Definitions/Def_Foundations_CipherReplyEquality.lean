import Definitions.Def_Foundations_HashExtensionCost
import Definitions.Def_Foundations_NonceChallengeSecurity

namespace Foundations.CipherReplyEquality
open SigabaNeo Cslib
abbrev W := List Bool
noncomputable def probe (p : Cipher.Params) (I : Impl Cipher.sig) (x y : W) :=
  HashExtensionProbe.machine (encodeTuple [x,y]) (encodeTuple [x,x]) (I.machine Cipher.Alg.enc).time

theorem experiments (p : Cipher.Params) (I : Impl Cipher.sig) (hc : Cipher.Correct p I)
    (det : (I.machine Cipher.Alg.enc).Deterministic) (x y : W)
    (hx : Cipher.IsMsg p x) (hy : Cipher.IsMsg p y) (hlen : x.length=y.length) (ne : x≠y) (b : Bool) :
    CPACipher.cpaExp p (Cipher.enc p I) b (probe p I x y)=PMF.pure ([!b],()) := by
  unfold CPACipher.cpaExp
  rw [←PMF.bind_const (uniformWord p.keyLen) (PMF.pure ([!b],()))]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have key := BitString.length_of_mem_support_uniformList hk
  have fixed (m : W) : ∃ c,Cipher.enc p I k m=PMF.pure c := by
    obtain ⟨r,hr⟩ := ElGamalM.run_pure_of_det _ det (encodeTuple [Cipher.paramsWord p,k,m])
    unfold Cipher.enc;rw [Glue.out1_eq_map _ _ rfl]
    exact ⟨_,by rw [hr,PMF.pure_map]⟩
  obtain ⟨a,ha⟩ := fixed x
  obtain ⟨c,hc'⟩ := fixed y
  have bound (m w : W) (h : Cipher.enc p I k m=PMF.pure w) : w.length≤(I.machine Cipher.Alg.enc).time :=
    ElGamalR.length_out1_le I Cipher.Alg.enc _ _ _ (show w∈(Cipher.enc p I k m).support by rw [h];simp)
  have diff : c≠a := by
    rintro rfl
    have h₀ := ElGamal.eq_pure_of_apply_eq_one (hc k x key hx)
    have h₁ := ElGamal.eq_pure_of_apply_eq_one (hc k y key hy)
    rw [Cipher.decryptLaw,ha,PMF.pure_bind] at h₀
    rw [Cipher.decryptLaw,hc',PMF.pure_bind] at h₁
    have hm : x∈(PMF.pure y).support := by rw [←h₁,h₀];simp
    exact ne ((PMF.mem_support_pure_iff ..).mp hm)
  rw [probe,HashExtensionProbe.driver_law]
  cases b <;> simp [CPACipher.cpaOracle,CPACipher.lorPair_encodeTuple _ _ _ _ hx hy hlen,
    CPACipher.lorPair_encodeTuple _ _ _ _ hx hx rfl,ha,hc',List.take_of_length_le (bound x a ha),
    List.take_of_length_le (bound y c hc'),diff]

theorem bound (p : Cipher.Params) (I : Impl Cipher.sig) (hc : Cipher.Correct p I)
    (det : (I.machine Cipher.Alg.enc).Deterministic) (x y : W)
    (hx : Cipher.IsMsg p x) (hy : Cipher.IsMsg p y) (hl : x.length=y.length) (ne : x≠y) :
    let A := probe p I x y
    let K := HashExtensionProbe.budget (4*x.length+2) (I.machine Cipher.Alg.enc).time
    A.cost≤K ∧ outputsOne (CPACipher.cpaExp p (Cipher.enc p I) false A)=1 ∧
      outputsOne (CPACipher.cpaExp p (Cipher.enc p I) true A)=0 ∧ (2^p.secBits>K → ¬CPACipher.CPASecure p I) := by
  intro A K
  have cost : A.cost≤K := HashExtensionProbe.estimate _ _ _ _ (by simp [GGM.length_encodeTuple',←hl];omega)
    (by simp [GGM.length_encodeTuple'];omega)
  have L := experiments p I hc det x y hx hy hl ne false
  have R := experiments p I hc det x y hx hy hl ne true
  have one : outputsOne (CPACipher.cpaExp p (Cipher.enc p I) false A)=1 := by rw [L];simp [outputsOne,prob,PMF.toOuterMeasure_pure_apply,Set.indicator]
  have zero : outputsOne (CPACipher.cpaExp p (Cipher.enc p I) true A)=0 := by rw [R];simp [outputsOne,prob,PMF.toOuterMeasure_pure_apply,Set.indicator]
  refine ⟨cost,one,zero,?_⟩
  intro high sec
  have h := sec A
  unfold IndistBits at h
  rw [one,zero] at h
  norm_num at h
  have z : 2^p.secBits≤A.cost := by exact_mod_cast h
  omega
end Foundations.CipherReplyEquality
