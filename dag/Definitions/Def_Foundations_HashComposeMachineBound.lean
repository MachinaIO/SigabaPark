import Definitions.Def_Foundations_HashComposeForward

/-! # Concrete clock-and-description loss for hash-then-PRF
Each fixed hash key gives a deterministic forwarding program. Coin fixing the
original machine bounds the independent ideal transcript by its clock; the
key average charges one uniform bound for the base PRF. -/
namespace Foundations.HashComposeMachineBound
open Cslib SigabaNeo SigabaNeo.Tape HashComposeMachineView HashComposeMachineSwitch
open EncodedPRFForward (clean reduction factor)

structure Encoder {K M X Y : Type} (c : Codec M Y) (d : Codec X Y) (h : K → M → X)
    (T B : ℕ) where
  program : K → Prog 6
  code : K → W → W
  loopFree : ∀ k, (program k).LoopFree
  coinFree : ∀ k, (program k).CoinFree
  computes : ∀ k, clean (program k) (code k) T
  length : ∀ k q, q.length ≤ T → (code k q).length ≤ B
  parse : ∀ k q, d.decodeQuery (0,code k q) = (c.decodeQuery (0,q)).map (h k)
  reply : ∀ k m y, c.encodeReply m y = d.encodeReply (h k m) y

noncomputable def budget {K M X Y : Type} [Fintype K] {c : Codec M Y} {d : Codec X Y}
    {h : K → M → X} {T B : ℕ} (e : Encoder c d h T B) (L : ℕ) :=
  Finset.univ.sup (fun k => factor (e.program k) T B L)

theorem outer_gap {K M X Y : Type} [Fintype K] [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (μ : PMF K) (h : K → M → X) (c : Codec M Y) (d : Codec X Y)
    (A : Machine 1) (x : W) (B L secBits : ℕ) (e : Encoder c d h A.time B)
    (size : ∀ z y, (d.encodeReply z y).length ≤ L) (F : PMF (X → Y))
    (prf : ∀ R : Machine 1, IndistBits secBits R.cost (win d R x F)
      (win d R x (Probability.PMF.uniformOfFintype (X → Y))))
 :
    let U := Probability.PMF.uniformOfFintype (X → Y)
    |win c A x (composeLaw μ h F) - win c A x (composeLaw μ h U)| ≤
      Real.sqrt ((budget e L * A.cost : ℕ) / (2:ℝ)^secBits) := by
  dsimp only
  let U := Probability.PMF.uniformOfFintype (X → Y)
  let R := fun k => reduction (e.program k) A B L
  have mix (G : PMF (X → Y)) : win c A x (composeLaw μ h G) =
      ((μ.bind fun k => G.bind (output d (R k) x)) true).toReal := by
    unfold win composeLaw
    rw [CarterWegman.prob_true,PMF.bind_bind]
    apply congrArg (fun g : K → PMF Bool => ((μ.bind g) true).toReal)
    funext k
    rw [PMF.bind_map]
    apply congrArg (PMF.bind G)
    funext g
    exact HashComposeForward.forward c d (h k) (e.code k) (e.program k) A B L (e.loopFree k)
      (e.coinFree k) (e.computes k) (e.length k) (e.parse k) (e.reply k) size x g
  rw [mix,mix]
  apply PRPSwitch.abs_bind_sub_le _ _ _ _ _ (Real.sqrt_nonneg _)
  intro k
  have bound := prf (R k)
  unfold IndistBits win at bound
  rw [CarterWegman.prob_true,CarterWegman.prob_true] at bound
  have cost : (R k).cost ≤ budget e L * A.cost := by
    apply (EncodedPRFForward.cost_le _ _ _ _ (e.loopFree k) (e.coinFree k)).trans
    exact Nat.mul_le_mul_right _ (Finset.le_sup (s := Finset.univ) (f := fun k => factor (e.program k) A.time B L) (Finset.mem_univ k))
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact bound.trans (by exact_mod_cast cost)

theorem security {K M X Y : Type} [Fintype K] [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (μ : PMF K) (h : K → M → X) (c : Codec M Y) (d : Codec X Y)
    (A : Machine 1) (x : W) (B L secBits : ℕ) (e : Encoder c d h A.time B)
    (size : ∀ z y, (d.encodeReply z y).length ≤ L) (F : PMF (X → Y))
    (prf : ∀ R : Machine 1, IndistBits secBits R.cost (win d R x F)
      (win d R x (Probability.PMF.uniformOfFintype (X → Y))))
    (ε : ℝ) (hn : 0 ≤ ε) (pair : ∀ a b, a≠b → prob μ (fun k => h k a = h k b) ≤ ε) :
    |win c A x (composeLaw μ h F) - win c A x (Probability.PMF.uniformOfFintype (M → Y))| ≤
      Real.sqrt ((budget e L * A.cost : ℕ) / (2:ℝ)^secBits) + (A.time.choose 2 : ℝ)*ε := by
  apply (abs_sub_le _ (win c A x (composeLaw μ h (Probability.PMF.uniformOfFintype (X → Y)))) _).trans
  exact add_le_add (outer_gap μ h c d A x B L secBits e size F prf) (switch_bound μ h c A x ε hn pair)

end Foundations.HashComposeMachineBound
