import Definitions.Def_Foundations_ThresholdVESSFirstRound
import Definitions.Def_Foundations_ThresholdSpanPivotCost
import Definitions.Def_Foundations_ThresholdVESSSimLaw

/-! The honest prover retains its zero-challenge response until the public
hash returns. Every resulting response coordinate is an affine update
whose slope is determined by the encrypted bit and its witness. -/
namespace Foundations.ThresholdVESSHonestAffine
open Cslib Cslib.Probability.PMF ElGamalStatementSigma SigmaCompose ThresholdVESSBitPlan
open ThresholdVESSFirstRound ThresholdVESSSimSchedule ThresholdVESSSimLaw
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)
variable (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q)
def slope : Coin N d → ZMod q
  | .inl (ij,l) =>
    if bits d (ThresholdFeldmanSharing.share a (x ij.1)).val ij.2 then ![0,0,r ij.1 ij.2] l
    else ![1,r ij.1 ij.2,0] l
  | .inr i => fold d (r i)

private theorem cpAffine (y : ElGamalStatementSigma.Cipher (Additive H)) (z : ZMod q) (p) (hp : p∈((cp g (Function.Embedding.refl (ZMod q))).prover z y).support)
    (c e : ZMod q) : p.2 (e+c)=p.2 e+c*z := by
  obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hp
  let nonce : ZMod q := t.2
  change nonce+(e+c)*z=nonce+e*z+c*z
  ring

theorem response (strategy : Strategy (Additive H) q N d) (good : strategy∈(first g pk x a r).support)
    (c : ZMod q) (j : Coin N d) :
    scalarAt H (answer strategy c) j=scalarAt H (answer strategy 0) j+c*slope x a r j := by
  classical
  obtain ⟨bs,hbs,next⟩ := (PMF.mem_support_bind_iff ..).mp good
  obtain ⟨ls,hls,he⟩ := (PMF.mem_support_bind_iff ..).mp next
  obtain rfl := (PMF.mem_support_pure_iff ..).mp he
  cases j with
  | inr i =>
    have h := cpAffine H g _ _ (ls i) ((mem_support_pi_iff ..).mp hls i) c 0
    simpa [scalarAt,answer,slope] using h
  | inl t =>
    obtain ⟨ij,l⟩ := t
    have h := (mem_support_pi_iff ..).mp hbs ij
    let b := bits d (ThresholdFeldmanSharing.share a (x ij.1)).val ij.2
    change bs ij∈((bitP g (Function.Embedding.refl (ZMod q))).prover (witness b _) _).support at h
    cases hb : b with
    | false =>
      simp only [hb,witness,Bool.false_eq_true,ite_false,bitP,orP] at h
      obtain ⟨z,_,h⟩ := (PMF.mem_support_bind_iff ..).mp h
      obtain ⟨p,hp,t,_,he⟩ := mem_pair.mp h
      have lin := cpAffine H g _ _ p hp c (-z)
      rw [show -z+c=c-z by ring] at lin
      fin_cases l <;> simp [scalarAt,answer,slope,←he,show bits d (ThresholdFeldmanSharing.share a (x ij.1)).val ij.2=b from rfl,hb] <;> first | exact lin | ring
    | true =>
      simp only [hb,witness,ite_true,bitP,orP] at h
      obtain ⟨z,_,h⟩ := (PMF.mem_support_bind_iff ..).mp h
      obtain ⟨t,_,p,hp,he⟩ := mem_pair.mp h
      have lin := cpAffine H g _ _ p hp c (-z)
      rw [show -z+c=c-z by ring] at lin
      fin_cases l <;> simp [scalarAt,answer,slope,←he,show bits d (ThresholdFeldmanSharing.share a (x ij.1)).val ij.2=b from rfl,hb] <;> first | exact lin | ring

theorem clocked (strategy : Strategy (Additive H) q N d) (good : strategy∈(first g pk x a r).support)
    (c : ZMod q) (j : Coin N d) :
    (ThresholdSpanPivotTape.cell q).M.run (ThresholdSpanPivotTape.arg 1 c (-(slope x a r j)) (scalarAt H (answer strategy 0) j))=
      PMF.pure (CurveField.word q (scalarAt H (answer strategy c) j).val) := by
  rw [ThresholdSpanPivotTape.run _ _ _ _ one_ne_zero,response H g pk x a r strategy good c j]
  simp
end Foundations.ThresholdVESSHonestAffine
