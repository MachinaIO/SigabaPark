import Definitions.Def_Foundations_SubsetSumCoinTape
import Definitions.Def_Foundations_ProximityMaskBias
import Definitions.Def_Foundations_ProximityPartyViews

/-! Figure 4.17 uses a uniform multiplier in the whole prime field. This bounded
sampler includes zero. Repeating it independently incurs at most the sum of the
binary-reduction biases, including after any Boolean transcript test. -/
namespace Foundations.ProximityMultiplier
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Probability.PMF

noncomputable def draw (P T : ℕ) [Fact P.Prime] : PMF (ZMod P) :=
  (uniformOfFintype (Fin (2^T))).map (fun x => (x.val : ZMod P))

theorem realize (P w T t : ℕ) [Fact P.Prime] (hw : 2*P ≤ 2^w) :
    (SubsetSumCoinTape.machine w P T).cost ≤ SubsetSumCoinTape.budget w T ∧
    (SubsetSumCoinTape.machine w P T).run [] = (draw P T).map (fun z => toBits w z.val) ∧
    (∀ (test : (Fin t → ZMod P) → Bool),
      dist ((pi fun _ : Fin t => draw P T).map test)
        ((uniformOfFintype (Fin t → ZMod P)).map test) ≤ t*((2^T % P : ℕ):ℝ)/(2:ℝ)^T) := by
  refine ⟨SubsetSumCoinTape.cost .., ?_, ?_⟩
  · rw [SubsetSumCoinTape.raw _ _ _ hw]
    change ((BitString.uniformList T).map ((fun i => toBits w (i%P)) ∘ val)) = _
    rw [← PMF.map_comp,DHM.map_val_uniformList]
    simp [draw,PMF.map_comp,Function.comp_def,ZMod.val_natCast]
  · intro test
    apply (dist_map_le _ _ _).trans
    rw [← pi_uniformOfFintype]
    apply (dist_pi_le_sum ..).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg t)
    simpa only [draw,Nat.cast_pow,Nat.cast_ofNat] using
      dist_map_natCast_uniformOfFintype_le (2^T) P

/-- Alice retains her master key. Even conditional on that key the two full views
have at most twice the accumulated multiplier-sampling error for every test. -/
theorem alice_bias {K : Type} (P w T t : ℕ) [Fact P.Prime] (hw : 2*P ≤ 2^w)
    (cnt : Fin t → ℕ) (derive : K → ProximityPartyViews.Masks P t) (k : K)
    (a b d : Fin t → ZMod P) (he : ∀ i, a i = b i ↔ a i = d i)
    (test : K × (Fin t → ℕ × ZMod P × ZMod P × Bool) → Bool) :
    let D := pi fun _ : Fin t => draw P T
    dist (D.map (test ∘ ProximityPartyViews.aliceView cnt derive a b k))
      (D.map (test ∘ ProximityPartyViews.aliceView cnt derive a d k)) ≤
        2*(t*((2^T%P:ℕ):ℝ)/(2:ℝ)^T) := by
  let D := pi fun _ : Fin t => draw P T
  let U := uniformOfFintype (Fin t → ZMod P)
  let observe := fun y => test ∘ ProximityPartyViews.aliceView cnt derive a y k
  have eq := ProximityPartyViews.key_visible P t (PMF.pure k) cnt derive a b d he
  simp only [PMF.pure_bind] at eq
  have same : U.map (observe b) = U.map (observe d) := by
    dsimp [observe,U]
    rw [← PMF.map_comp,← PMF.map_comp,eq]
  have bound := (realize P w T t hw).2.2
  have triangle := dist_triangle (D.map (observe b)) (U.map (observe b)) (D.map (observe d))
  rw [same,dist_comm (U.map (observe d))] at triangle
  have left := bound (observe b)
  change dist (D.map (observe b)) (U.map (observe b)) ≤ _ at left
  rw [same] at left
  change dist (D.map (observe b)) (D.map (observe d)) ≤ _
  linarith [bound (observe d)]

end Foundations.ProximityMultiplier
