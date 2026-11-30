import Definitions.Def_Foundations_Impl_GenericThresholdDecC
import Definitions.Def_Foundations_Impl_Shamir

/-! # Fixed-width shares of the polynomial sharing machine over GF(2^k) -/
namespace Foundations.GenericThresholdDecC
open SigabaNeo

theorem shamir_width (S : Shamir.Setup) : FixedWidth S.space S.params S.impl (fun _ => True) S.k := by
  intro m _ w hw
  rw [S.share_eq (m : S.Fld),PMF.mem_support_map_iff] at hw
  obtain ⟨u,_,rfl⟩ := hw
  refine ⟨(List.range' 1 S.N).map (S.shareW m u),by simp [Shamir.Setup.params],rfl,?_⟩
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  rw [S.shareW_eq (m : S.Fld) u j]
  exact Shamir.length_bits _ _

end Foundations.GenericThresholdDecC
