import Definitions.Def_Foundations_CMACTruncatedGame

open SigabaNeo Cslib Foundations Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.HashComposeMachineView Foundations.CMACTruncatedGame

theorem solution {n T w : ℕ} (hn : 0<n) (hw : w≤n) (r : W) (hr : r.length+1=n)
    (a : Tree (Relay.WordLe T) (Block w)) (Q : ℕ) (limit : ∀ f,(transcript f a).2.length≤Q)
    (F : PMF (Block n → Block n)) :
    let t := test hn (r++[true]) a
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let R := Probability.PMF.uniformOfFintype (Relay.WordLe T → Block w)
    (∀ g,(transcript g t).2.length≤1+(T/n+1)*Q) ∧
    |prob F (fun g => (transcript (tag hn (r++[true]) w g) a).1=true)-win R a| ≤
      |win F t-win U t|+(((Q+1:ℕ):ℝ)^2*((T/n+1:ℕ):ℝ)^2/(2*2^n)+12*((Q+1).choose 2:ℝ)/2^n) := by
  dsimp only
  refine ⟨fun g => (execution hn _ a g).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (limit _)) _),?_⟩
  have eq : prob F (fun g => (transcript (tag hn (r++[true]) w g) a).1=true)=win F (test hn (r++[true]) a) := by
    unfold win
    simp only [(execution hn _ a _).1]
  rw [eq]
  apply (abs_sub_le _ (win (Probability.PMF.uniformOfFintype _) (test hn (r++[true]) a)) _).trans
  exact add_le_add le_rfl (smooth hn hw r hr a Q limit)
