import Definitions.Def_Foundations_HashPrediction

open Foundations Foundations.HashPrediction SigabaNeo

theorem solution (p : UHF.BoundParams) (I : Impl UHF.sig)
    (h : UHF.EpsPUF p I) (he : 0 ≤ p.eps) (hm : Nontrivial (Msg p.msgLens))
    (A : PMF (Strategy p)) :
    prob (A.bind (forge p I)) (· = true) ≤ (p.eps : ℝ) := by
  classical
  apply mix_le _ _ _ (by exact_mod_cast he)
  rintro ⟨q, f⟩
  cases q with
  | none =>
    obtain ⟨m, hm⟩ := exists_ne (f []).1
    have hn : (f []).1.val ≠ m.val := fun e => hm (Subtype.ext e.symm)
    apply le_trans (le_of_eq _) (h m.val m.property (fun _ => ((f []).1.val, (f []).2)))
    congr 1
    unfold forge UHF.pufLaw
    apply congrArg (PMF.bind _)
    funext k
    obtain ⟨y, hy⟩ := CarterWegmanPoly.hash_pure I (UHF.boundParamsWord p) k m.val
    simp [hy, hn, (f []).1.property]
  | some m =>
    apply le_trans (le_of_eq _) (h m.val m.property (fun t => ((f t).1.val, (f t).2)))
    congr 1
    unfold forge UHF.pufLaw
    apply congrArg (PMF.bind _)
    funext k
    obtain ⟨y, hy⟩ := CarterWegmanPoly.hash_pure I (UHF.boundParamsWord p) k m.val
    simp only [hy, PMF.pure_bind]
    by_cases e : (f y).1.val = m.val
    · simp [e, hy]
    · have e' := Ne.symm e
      simp [e, e', (f y).1.property]
