import Definitions.Def_Foundations_ThresholdVESSSimLaw

/-! Joint statistical error of the entire encoded VESS transcript for any
public board and fixed common challenge, including all reused response fields. -/
namespace Foundations.ThresholdVESSSimPrecision
open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.Crypto.Protocols.SigmaProtocol
open ThresholdVESSSimSchedule ThresholdVESSSimLaw ThresholdVESSBitPlan ElGamalStatementSigma
open scoped ENNReal
variable {q N d k P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)

abbrev Rows (N d q : ℕ) := (Bit N d → Fin 3 → ZMod q) × (Fin N → ZMod q)
noncomputable def splitCoins : (Fin (count (Coin N d)) → ZMod q) ≃ Rows N d q where
  toFun r := (fun ij j => r (idx _ (.inl (ij,j) : Coin N d)),fun i => r (idx _ (.inr i : Coin N d)))
  invFun z := fun i => Sum.elim (fun a : Bit N d × Fin 3 => z.1 a.1 a.2) z.2 ((idx _).symm i)
  left_inv r := by funext i;generalize h : (idx (Coin N d)).symm i=a;have eq := (idx (Coin N d)).apply_symm_apply i;rw [h] at eq;cases a <;> simp [←eq]
  right_inv z := by ext <;> simp

theorem ideal (c : ZMod q) :
    (uniformOfFintype (Fin (count (Coin N d)) → ZMod q)).map
      (fun r => transcript H g pk x B c (r ∘ idx _))=ThresholdVESSSigma.simulate g pk x B c := by
  classical
  let bf := fun (ij : Bit N d) => ElGamalBitCoins.simulate g (bitStatement pk B ij.1 ij.2) c
  let lf := fun (i : Fin N) (z : ZMod q) => (commitment g (link pk x B i) z c,z)
  have hbit : (pi (fun ij : Bit N d => (bitP g (Function.Embedding.refl (ZMod q))).sim
      (choices g (bitStatement pk B ij.1 ij.2)) c))=(uniformOfFintype (Bit N d → Fin 3 → ZMod q)).map (fun r ij => bf ij (r ij)) := by
    simp_rw [←ElGamalBitCoins.simulator]
    rw [pi_map,pi_uniformOfFintype]
  have each (i : Fin N) : (cp g (Function.Embedding.refl (ZMod q))).sim (link pk x B i) c =
      (uniformOfFintype (ZMod q)).map (lf i) := by rfl
  have hlink : pi (fun i : Fin N => (cp g (Function.Embedding.refl (ZMod q))).sim (link pk x B i) c) =
      (uniformOfFintype (Fin N → ZMod q)).map (fun r i => lf i (r i)) := by
    simp_rw [each];rw [pi_map,pi_uniformOfFintype]
  let f := fun z : Rows N d q => ((fun ij => bf ij (z.1 ij)),fun i => lf i (z.2 i))
  change (uniformOfFintype _).map (f ∘ splitCoins)=_
  rw [←PMF.map_comp,uniformOfFintype_map_equiv,←uniformOfFintype_prod]
  unfold ThresholdVESSSigma.simulate
  rw [hbit,hlink]
  simp [f,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def]
  rfl

theorem close (w b t : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (c : ZMod q) :
    CloseTo ((machine q P N d w b t).run (input H g pk x B w b c))
      ((ThresholdVESSSigma.simulate g pk x B c).map (output H g pk x B w b c))
      ((3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t)) := by
  rw [execution H g pk x B w b t hw hn hb,←ideal H g pk x B c,PMF.map_comp]
  have h := (ThresholdReductionSetupTape.draws_close (q:=q) t (count (Coin N d))).map
    (fun r => output H g pk x B w b c (transcript H g pk x B c (r ∘ idx _)))
  simpa [count,Coin,Bit,Nat.mul_comm,Function.comp_def] using h

end Foundations.ThresholdVESSSimPrecision
