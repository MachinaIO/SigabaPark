import Definitions.Def_Foundations_ThresholdVESSDealerSound

/-! Interpolation of an adaptively chosen malicious dealer board. The
extractor uses k private recipient shares and the public evaluation points.
Its conditional failure event is charged to the sampled oracle challenge. -/
namespace Foundations.ThresholdVESSDealerExtract
open SigabaNeo Cslib ROM ThresholdVESSBitPlan ThresholdVESSDealerSound Polynomial
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)
variable (idx : Fin k → Fin N) (sk : Fin k → ZMod q)
noncomputable def extract (B : Bd (N:=N) (k:=k) (d:=d) H) :=
  Polynomial.toFn k (Lagrange.interpolate Finset.univ (x ∘ idx) (fun j => ThresholdVESSSigma.readBits g B (sk j) (idx j)))
def explains (B : Bd (N:=N) (k:=k) (d:=d) H) (a : Fin k → ZMod q) :=
  (∀ j,B.commitment j=a j • g) ∧ ∀ (i : Fin N) (s : ZMod q),pk i=s • g →
    ThresholdVESSSigma.readBits g B s i=ThresholdFeldmanSharing.share a (x i)

theorem recovery (idxDistinct : Function.Injective (x ∘ idx)) (keys : ∀ j,pk (idx j)=sk j • g)
    (gen : Function.Bijective (fun a : ZMod q => a • g)) (B : Bd (N:=N) (k:=k) (d:=d) H)
    (ok : ¬bad H g pk x B) : explains H g pk x B (extract H g x idx sk B) := by
  classical
  obtain ⟨a,ha⟩ : ∃ a : Fin k → ZMod q,∀ j,a j • g=B.commitment j := Classical.axiomOfChoice (fun j => gen.2 (B.commitment j))
  have relation (i : Fin N) (s : ZMod q) (hk : pk i=s • g) : ThresholdVESSSigma.readBits g B s i=ThresholdFeldmanSharing.share a (x i) := by
    apply gen.1
    have same : ThresholdVESSSigma.readBits g B s i • g=expected B.commitment (x i) := by
      by_contra h; exact ok ⟨i,s,hk,h⟩
    change ThresholdVESSSigma.readBits g B s i • g=_
    rw [same,←funext ha]
    simp [expected,ThresholdFeldmanSharing.share,Finset.sum_smul,smul_smul,mul_comm]
  have he := Lagrange.eq_interpolate_of_eval_eq (s:=Finset.univ) idxDistinct.injOn
    (f:=ofFn k a) (by simpa using ofFn_degree_lt a)
    (r:=fun j => ThresholdVESSSigma.readBits g B (sk j) (idx j))
    (fun j _ => (ThresholdDKGExtract.eval_coeff a _).trans (relation _ _ (keys j)).symm)
  have eq : extract H g x idx sk B=a := by rw [extract,←he,toFn_comp_ofFn_eq_id]
  exact eq ▸ ⟨fun j => (ha j).symm,relation⟩

theorem extraction (w b n : ℕ) (h : ROM.Params) (hw : P≤2^w) (hg : g≠0) (bits : 2^h.outLen≤q)
    (A : Dealer (N:=N) (k:=k) (d:=d) H) (Q : ℕ) (hq : A.IsQueryBounded Q)
    (idxDistinct : Function.Injective (x ∘ idx)) (keys : ∀ j,pk (idx j)=sk j • g)
    (gen : Function.Bijective (fun a : ZMod q => a • g)) :
    (experiment H g pk x w b h A).toOuterMeasure {z |
      let v := z.1
      let B := v.1.1
      let fs := decodeTuple 2 v.1.2
      let salt := fs.getD 0 []
      let raw := fs.getD 1 []
      let c := ThresholdVESSSaltedROM.challenge q v.2
      ¬explains H g pk x B (extract H g x idx sk B) ∧ salt.length=n ∧
        (ThresholdVESSPublicVerify.address H g pk x B w b v.1.2).length≤h.maxInput ∧
        v.1.2=ThresholdVESSProgrammedProof.reply salt raw ∧ raw=ThresholdVESSSimLaw.output H g pk x B w b c
          (ThresholdVESSSimLaw.transcript H g pk x B c (ThresholdVESSSaltedChecker.coins b raw))} ≤
        (Q+1:ℕ)*(1/2^h.outLen) := by
  apply le_trans _ (sound H g pk x w b n h hw hg bits A Q hq)
  apply MeasureTheory.OuterMeasure.mono
  intro z hz
  refine ⟨?_,hz.2⟩
  by_contra hgood
  exact hz.1 (recovery H g pk x idx sk idxDistinct keys gen _ hgood)
end Foundations.ThresholdVESSDealerExtract
