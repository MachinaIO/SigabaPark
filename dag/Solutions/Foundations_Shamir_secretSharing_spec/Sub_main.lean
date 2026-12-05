import Definitions.Def_Foundations_Impl_Shamir
import CslibFrontier.Probability.PMF.Bind

open SigabaNeo Foundations

theorem solution (R : Registry) (S : Shamir.Setup) :
    Spec (SecretSharing S.space S.params) R (S.submission R) := by
  -- correctness: every output of `G` is the tuple of the `N` shares of some coins `u`, and `C` on
  -- any `t` of them returns `α` (Lagrange interpolation at `0`)
  have hcorrect : SecretSharing.Correct S.space S.params S.impl := by
    intro (α : S.Fld) w hw J hJ
    rw [S.share_eq, PMF.support_map] at hw
    obtain ⟨u, -, rfl⟩ := hw
    obtain ⟨hJsub, hJt⟩ := hJ
    have hJt' : J.card = S.t := hJt
    refine ⟨(J.sort (· ≤ ·)).map (S.shareW α u), S.restrict_sharesWord J hJsub α u, ?_⟩
    rw [S.combine_eq J hJsub hJt' _ (by simpa using hJt')
      (fun y hy => by
        simp only [List.mem_map] at hy
        obtain ⟨j, -, rfl⟩ := hy
        rw [Shamir.Setup.shareW, Shamir.length_cxorW, Shamir.length_bits]),
      S.combW_shares J hJsub hJt' α u]
    exact PMF.pure_apply_self _
  -- security: XOR with a fixed word maps the coins of `α'` onto coins of `α` with the same
  -- shares in `J`; the uniform law is invariant under it
  have hsecure : SecretSharing.Secure S.space S.params S.impl := by
    intro (α : S.Fld) (α' : S.Fld) J hJ
    obtain ⟨hJsub, hJt⟩ := hJ
    obtain ⟨d, hd, hdJ⟩ := S.exists_shift_word J hJsub hJt α α'
    have hlaw : ∀ β : S.Fld, SecretSharing.sharesAtLaw (Z := S.space) S.params S.impl β J =
        (Cslib.BitString.uniformList S.m).map fun u => some ((J.sort (· ≤ ·)).map (S.shareW β u)) := by
      intro β
      unfold SecretSharing.sharesAtLaw
      rw [S.share_eq, PMF.map_comp]
      congr 1
      funext u
      exact S.restrict_sharesWord J hJsub β u
    rw [hlaw, hlaw]
    have hcongr : (Cslib.BitString.uniformList S.m).map
          (fun u => some ((J.sort (· ≤ ·)).map (S.shareW α u))) =
        (Cslib.BitString.uniformList S.m).map
          ((fun u => some ((J.sort (· ≤ ·)).map (S.shareW α' u))) ∘ fun u => OTP.xorWord u d) := by
      rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
      have hu' := Cslib.BitString.length_of_mem_support_uniformList hu
      simp only [Function.comp_apply]
      congr 2
      refine List.map_congr_left fun j hj => ?_
      exact hdJ u hu' j ((Finset.mem_sort _).mp hj)
    rw [hcongr, ← PMF.map_comp,
      Cslib.BitString.uniformList_map_of_bijective _ (OTP.xorWord_right_bijective d)
        (fun u => OTP.length_xorWord u d) S.m]
  refine ⟨fun (i : Fin 2) _ => ?_, ?_⟩
  · show (if i = 0 then SecretSharing.Correct S.space S.params S.impl
      else SecretSharing.Secure S.space S.params S.impl)
    split_ifs
    · exact hcorrect
    · exact hsecure
  · show SecretSharing.cost S.impl ≤ S.Ncost
    exact S.cost_le
