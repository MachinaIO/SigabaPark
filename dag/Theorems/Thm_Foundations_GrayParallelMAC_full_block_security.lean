import Definitions.Def_Foundations_GrayParallelMAC

open Foundations SigabaNeo Cslib Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.GrayParallelMAC

theorem Foundations.GrayParallelMAC.full_block_security (n Q : ℕ) {K : Type} [Field K] (e : Block n ≃+ K) (X : K) (hX : X≠0) (hn : 0<n) (F : PMF (Block n → Block n))
    (a : Tree (Block n) (Block n)) (limit : ∀ f,(transcript f a).2.length ≤ Q) :
    let d := finalPerm e X hX
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let win := fun (H : PMF (Block n → Block n)) t => prob (H.map fun f => (transcript f t).1) (·=true)
    (∀ g,(transcript g (CMACOneBlockSecurity.test d a)).2.length ≤ Q+1) ∧
      |win (F.map (fun g x => GrayParallelMAC.tag e X hn g (PRF.funWord x))) a - win U a| ≤
        |win F (CMACOneBlockSecurity.test d a) - win U (CMACOneBlockSecurity.test d a)| + (Q:ℝ)/2^n := by
  sorry
