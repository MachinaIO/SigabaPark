import Definitions.Def_Foundations_CMACSeededCBC
import Definitions.Def_Foundations_RandomPrefixHybrid

/-! CBC smoothing with the cost of conflicting prefixes charged only in the ideal experiment. -/
namespace Foundations.CMACPrefixLoss
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion RandomPrefixGuard
abbrev Input (n L : ℕ) := CBCInput n L
def rel {n L : ℕ} (x y : Input n L) := (cbcInputBlocks x).IsPrefix (cbcInputBlocks y) ∨ (cbcInputBlocks y).IsPrefix (cbcInputBlocks x)
noncomputable def win {n L : ℕ} (D : PMF (Input n L → Block n)) (a : Tree (Input n L) (Block n)) :=
  prob D fun g => (transcript g a).1=true
noncomputable def loss {n L : ℕ} (a : Tree (Input n L) (Block n)) :=
  prob (Probability.PMF.uniformOfFintype (Input n L → Block n)) fun g => Bad rel (transcript g a).2

theorem smoothing {n L : ℕ} (a : Tree (Input n L) (Block n)) (Q : ℕ)
    (limit : ∀ g,(transcript g a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Input n L → Block n)
    |win (U.map cbcMacFinite) a-win V a| ≤ (Q:ℝ)^2*(L:ℝ)^2/(2*2^n)+loss a := by
  classical
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  let V := Probability.PMF.uniformOfFintype (Input n L → Block n)
  let R := U.map (cbcMacFinite (n:=n) (ℓ:=L))
  let t := fun b => guardQuery rel id b [] a
  let stop := fun b (g : Input n L → Block n) => if Bad rel (transcript g a).2 then b else (transcript g a).1
  have hp (b : Bool) (g : Input n L → Block n) := path rel (fun _ _ h => h.symm) id b g a [] (by simp [Bad])
  have eq (b : Bool) (g : Input n L → Block n) : (transcript g (t b)).1=stop b g := by
    simpa [t,stop,conflict] using (hp b g).1
  have bound (b : Bool) : |win R (t b)-win V (t b)|≤(Q:ℝ)^2*(L:ℝ)^2/(2*2^n) := by
    have adm : CBCAdmissible Q (t b) := by
      intro g
      refine ⟨?_,(hp b g).2.2.trans (limit _)⟩
      intro x hx y hy ne pre
      apply (hp b g).2.1
      exact ⟨x,hx,y,hy,ne,Or.inl pre⟩
    have h := CBCSharpAdaptive.adaptive n Q L (PMF.pure (t b)) (by
      intro z hz;have mem := (PMF.mem_support_iff ..).mpr hz;rw [PMF.mem_support_pure_iff] at mem;exact mem ▸ adm)
    simp only [cbcRealSuccess,cbcIdealSuccess,Bind.bind,Pure.pure,PMF.pure_bind] at h
    have mapped {α : Type} (D : PMF α) (f : α → Bool) : prob D (fun z => f z=true)=((D.map f) true).toReal := by
      rw [←CarterWegman.prob_true];unfold prob;rw [PMF.toOuterMeasure_map_apply];rfl
    rw [win,win,mapped,mapped]
    change |((U.map (fun g => (transcript (cbcMacFinite g) (t b)).1)) true).toReal-
      ((V.map (fun g => (transcript g (t b)).1)) true).toReal|≤_ at h
    simpa only [R,PMF.map_comp,Function.comp_def] using h
  have lo : win R (t false)≤win R a := by
    apply Signature.prob_mono;intro g h;rw [eq] at h;unfold stop at h;split at h <;> simp_all
  have hi : win R a≤win R (t true) := by
    apply Signature.prob_mono;intro g h;rw [eq];unfold stop;split <;> simp_all
  have up : win V (t true)≤win V a+loss a := by
    apply RandomPrefixHybrid.union_le;intro g h;rw [eq] at h;unfold stop at h;split at h <;> simp_all
  have down : win V a≤win V (t false)+loss a := by
    apply RandomPrefixHybrid.union_le;intro g h;rw [eq];unfold stop;split <;> simp_all
  change |win R a-win V a|≤_
  exact abs_sub_le_iff.mpr ⟨by linarith [(abs_le.mp (bound true)).2],by linarith [(abs_le.mp (bound false)).1]⟩
end Foundations.CMACPrefixLoss
