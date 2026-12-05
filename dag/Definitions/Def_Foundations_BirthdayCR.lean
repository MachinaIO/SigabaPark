import Definitions.Def_Foundations_BirthdayCost
import Definitions.Def_Foundations_ElGamal_Reduction

namespace Foundations.BirthdayCR
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib Probability.PMF BirthdayRecordTape
open scoped ENNReal

def inputBound (p : CRHash.Params) (c : ℕ) := 2*(CRHash.paramsWord p).length+2*c+2

noncomputable def adversary (p : CRHash.Params) (I : Impl CRHash.sig) (n : ℕ) :=
  BirthdayEvaluator.machine I (inputBound p (I.machine CRHash.Alg.setup).time)
    (DistinctDigest.samples (2^p.digestLen)) n p.digestLen

theorem average {α : Type} (μ : PMF α) (f : α → PMF Bool)
    (h : ∀ x ∈ μ.support, (1/2 : ℝ) ≤ prob (f x) (· = true)) :
    (1/2 : ℝ) ≤ prob (μ.bind f) (· = true) := by
  let E := {b : Bool | b = true}
  have hc : (1/2 : ℝ≥0∞).toReal = (1/2 : ℝ) := by norm_num
  change _ ≤ ((μ.bind f).toOuterMeasure E).toReal
  rw [← hc]
  apply ENNReal.toReal_mono (HashSign.outer_ne_top (μ.bind f) E)
  rw [PMF.toOuterMeasure_bind_apply]
  calc (1/2 : ℝ≥0∞) = (∑' x, μ x)*(1/2) := by rw [μ.tsum_coe,one_mul]
       _ = ∑' x, μ x*(1/2) := ENNReal.tsum_mul_right.symm
       _ ≤ _ := by
         apply ENNReal.tsum_le_tsum
         intro x
         by_cases hx : x ∈ μ.support
         · apply mul_le_mul_of_nonneg_left _ zero_le
           apply (ENNReal.toReal_le_toReal (by norm_num) (HashSign.outer_ne_top (f x) E)).mp
           rw [hc]; exact h x hx
         · rw [(PMF.apply_eq_zero_iff μ x).mpr hx]; simp

noncomputable def check (p : CRHash.Params) (I : Impl CRHash.sig) (key w : W) := match decodeArgs 2 w with
  | some [a,b] => CRHash.isCollision p I key a b
  | _ => PMF.pure false

theorem success (p : CRHash.Params) (I : Impl CRHash.sig) (n : ℕ) (hn : n ∈ p.msgLens)
    (hw : CRHash.WellDefined p I) (hm : 100*2^p.digestLen ≤ 2^n) :
    (1/2 : ℝ) ≤ prob (CRHash.crExp p I (adversary p I n)) (· = true) := by
  change _ ≤ prob ((CRHash.setup p I).bind fun key =>
    ((adversary p I n).run (encodeTuple [CRHash.paramsWord p,key])).bind (check p I key)) _
  apply average
  intro key hk
  let t := p.digestLen
  let k := DistinctDigest.samples (2^t)
  let B := inputBound p (I.machine CRHash.Alg.setup).time
  have hx : (encodeTuple [CRHash.paramsWord p,key]).length ≤ B := by
    have he := ElGamalR.length_out1_le I CRHash.Alg.setup (CRHash.paramsWord p) [] key hk
    simp [B,inputBound,encodeTuple_cons,encodeTuple_nil]; omega
  let f := fun a : Fin n → Bool => HashSign.hashFn p I key (List.ofFn a)
  have hlen (a) : (f a).length = t := by
    have hh := hw key (List.ofFn a) hk (by simpa [CRHash.IsMsg,HasLen] using hn)
    rw [HashSign.hash_eq] at hh
    exact HashSign.of_prob_pure_eq_one (f a) (fun h => h.length = t) hh
  let H := fun (a : Fin n → Bool) (j : Fin t) => (f a)[j.val]'(by rw [hlen]; exact j.isLt)
  have hH (a) : f a = List.ofFn (H a) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj; simp [H]
  have hrun := BirthdayEvaluator.runs p I key B n k t hx H hH
  change _ ≤ prob (((BirthdayEvaluator.machine I B k n t).run _).bind _) _
  rw [hrun,PMF.bind_map]
  have bound : (1/2 : ℝ) ≤ prob (iid (uniformOfFintype (Fin n → Bool)) k) (DistinctDigest.collision H) := by
    have hc : Fintype.card (Fin t → Bool) = 2^t := by simp
    have h := DistinctDigest.probability H (by simpa [t] using hm)
    change (1/2 : ℝ) ≤ prob (iid (uniformOfFintype (Fin n → Bool)) _) _ at h
    rw [hc] at h
    exact h
  apply bound.trans (HashSign.prob_le_bind _ _ _ _ ?_)
  intro v _ hv b hb
  obtain ⟨a,d,had,he,out⟩ := BirthdayPacked.extracts H v hv
  simp only [Function.comp_apply,out,check,
    show decodeArgs 2 (encodeTuple [List.ofFn a,List.ofFn d]) = some [List.ofFn a,List.ofFn d] from
      CPACipher.decodeArgs_encodeTuple [List.ofFn a,List.ofFn d]] at hb
  have hmsg (a : Fin n → Bool) : CRHash.IsMsg p (List.ofFn a) := by simpa [CRHash.IsMsg,HasLen] using hn
  have hd : List.ofFn a ≠ List.ofFn d := fun e => had (List.ofFn_injective e)
  have eq : HashSign.hashFn p I key (List.ofFn a) = HashSign.hashFn p I key (List.ofFn d) :=
    (hH a).trans ((congrArg List.ofFn he).trans (hH d).symm)
  have ew : CRHash.isCollision p I key (List.ofFn a) (List.ofFn d) = PMF.pure true := by
    simp [CRHash.isCollision,hmsg,hd,HashSign.hash_eq,eq]
  rw [ew,PMF.support_pure] at hb
  exact hb

end Foundations.BirthdayCR
