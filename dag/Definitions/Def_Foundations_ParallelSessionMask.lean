import Definitions.Def_Foundations_ResidueMaskSampling
import Definitions.Def_Foundations_ParallelMACGame

/-! One bounded binary draw for the entire adaptive PMAC experiment. -/
namespace Foundations.ParallelSessionMask
open SigabaNeo Cslib NumberKit EncodedPRF ParallelMACGame
open scoped ENNReal

noncomputable def sample {p : ℕ} (t : ℕ) (K : ZMod p → PMF Bool) :=
  (uniformWord t).bind fun w => K ((Lattices.Algo.val w % p : ℕ) : ZMod p)

theorem distance {p : ℕ} [NeZero p] (t : ℕ) (K : ZMod p → PMF Bool) :
    |prob (sample t K) (·=true) -
      prob ((Probability.PMF.uniformOfFintype (ZMod p)).bind K) (·=true)| ≤ (p:ℝ)/2^t := by
  let H := fun n : ℕ => K (n : ZMod p)
  let D := sample t K
  let U := (Probability.PMF.uniformOfFintype (ZMod p)).bind K
  have realEq : D=(expSampler p t).bind H := by
    have eq := DHM.DHImpl.map_coins t p id
    simp only [PMF.map_id,id_eq] at eq
    rw [←eq,PMF.bind_map]; rfl
  have idealEq : U=(uniformZ p).bind H := by
    change (Probability.PMF.uniformOfFintype (ZMod p)).bind K = (uniformZ p).bind (K ∘ fun n : ℕ => (n : ZMod p))
    rw [←PMF.bind_map,ResidueMaskSampling.cast_uniform]
  have side (b : Bool) : (D b).toReal ≤ (U b).toReal + (p:ℝ)/2^t := by
    have h := tsum_mul_le_of_dominated (expSampler_dominated (Nat.pos_of_ne_zero (NeZero.ne p)) t)
      (fun n => H n b) (fun n => (H n).coe_le_one b)
    simp only [ENNReal.ofReal_zero,add_zero,←PMF.bind_apply,←realEq,←idealEq] at h
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (U.apply_ne_top b)) h
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh
    have lim := ENNReal.toReal_mono ENNReal.one_ne_top (U.coe_le_one b)
    simp only [ENNReal.toReal_one] at lim
    nlinarith [mul_le_mul_of_nonneg_left lim (show 0≤(p:ℝ)/2^t by positivity)]
  have tot (P : PMF Bool) : (P true).toReal+(P false).toReal=1 := by
    rw [←ENNReal.toReal_add (P.apply_ne_top _) (P.apply_ne_top _)]
    have h : P true+P false=1 := by simpa [tsum_fintype,add_comm] using P.tsum_coe
    rw [h,ENNReal.toReal_one]
  simp only [CarterWegman.prob_true]
  change |(D true).toReal-(U true).toReal| ≤ _
  exact abs_le.mpr ⟨by linarith [tot D,tot U,side false],by linarith [side true]⟩

noncomputable def session {p L : ℕ} [Fact p.Prime] {Y : Type} [AddCommGroup Y]
    (i : Fin L ↪ ZMod p) (F : PMF (ZMod p → Y)) (G : PMF (Y → Y))
    (a : Tree (Msg p L) Y) (k : ZMod p) :=
  run G (F.map fun f => f ∘ ParallelMaskPrime.offset i k) a

theorem security {p L : ℕ} [Fact p.Prime] {Y : Type} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    (t : ℕ) (i : Fin L ↪ ZMod p) (F : PMF (ZMod p → Y)) (G : PMF (Y → Y))
    (a : Tree (Msg p L) Y) (Q : ℕ) (limit : ∀ f, (transcript f a).2.length ≤ Q) :
    let U := Probability.PMF.uniformOfFintype (ZMod p → Y)
    let V := Probability.PMF.uniformOfFintype (Y → Y)
    let R := Probability.PMF.uniformOfFintype (Msg p L → Y)
    let w := fun G' F' => prob (run G' (masked i F') a) (·=true)
    |prob (sample t (session i F G a)) (·=true) - prob (R.map fun f => (transcript f a).1) (·=true)| ≤
      (p:ℝ)/2^t + (|w G F - w V F| + |w V F - w V U| + ((Q*L).choose 2 : ℝ)/p +
        (Q.choose 2 : ℝ)/Fintype.card Y) := by
  have h := distance t (session i F G a)
  have eq : (Probability.PMF.uniformOfFintype (ZMod p)).bind (session i F G a) = run G (masked i F) a := by
    unfold session run masked
    rw [PMF.bind_comm]
    simp only [PMF.map_bind]
  rw [eq] at h
  exact (abs_sub_le _ _ _).trans (add_le_add h (ParallelMACGame.security i F G a Q limit).2.2)
end Foundations.ParallelSessionMask
