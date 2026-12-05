import Definitions.Def_Foundations_ThresholdBLSEmbedding
import Definitions.Def_Foundations_PrimeShamirTapeSchemes

/-! The Shamir instance of the threshold BLS combiner and simulator. -/
namespace Foundations.ThresholdBLSShamir
open SigabaNeo Pairing ThresholdBLSLinear Cslib.Crypto.Protocols.SecretSharing
variable (P : Certified.Params) {N : ℕ} (p : Shamir.Params (F P) (Fin N))

noncomputable def matrix (i : Fin N) : ThresholdSpanSharing.Form (F P) (Fin p.threshold → F P) where
  toFun v := v.1+∑ j,(p.point i)^(j.val+1)*v.2 j
  map_add' v w := by simp [mul_add,Finset.sum_add_distrib];ring
  map_smul' a v := by simp [Finset.mul_sum,mul_add,mul_left_comm]

theorem row (i : Fin N) (a : F P) (r : Fin p.threshold → F P) :
    matrix P p i (a,r)=Shamir.share p r a i := by
  simpa [matrix,PrimeShamirWords.eval,PrimeShamirTapeSchemes.shamirRow] using PrimeShamirTapeSchemes.shamir_eval p i r a

theorem combine (J : Finset (Fin N)) (authorized : Shamir.authorized p J) :
    ∃ w : J → F P, ∀ a r, ∑ j,w j*matrix P p j (a,r)=a := by
  classical
  letI : DecidableEq J := fun a b => Classical.propDecidable (a=b)
  let x := fun i : J => p.point i
  refine ⟨fun j => (Lagrange.basis Finset.univ x j).coeff 0,?_⟩
  intro a r
  have main := (Shamir.scheme p).correct r a J authorized
  change Shamir.Polynomial.reconstruct x (fun j => Shamir.share p r a j)=a at main
  simpa [Shamir.Polynomial.reconstruct,Lagrange.interpolate_apply,Polynomial.eval_zero,
    Polynomial.eval_finsetSum,row,mul_comm] using main

theorem unqualified (J : Finset (Fin N)) (unauthorized : ¬Shamir.authorized p J) :
    ¬ThresholdSpanSharing.accepts (matrix P p) J := by
  classical
  intro yes
  obtain ⟨w,hw⟩ := ThresholdSpanSharing.reconstruct _ _ yes
  let read := fun (f : J → F P) => ∑ j,w j*f j
  have h := (Shamir.scheme p).view_indist J unauthorized 0 1
  have same := congrArg (PMF.map read) h
  have law (a : F P) : (PMF.map read ((Cslib.Probability.PMF.uniformOfFintype (Fin p.threshold → F P)).map
      (fun r (i : J) => Shamir.share p r a i)))=PMF.pure a := by
    rw [PMF.map_comp]
    have const : (read ∘ (fun r (i : J) => Shamir.share p r a i))=fun _ => a := by
      funext r;simpa [read,Function.comp_def,row] using hw a r
    rw [const];exact PMF.map_const ..
  have eqn : PMF.pure (0 : F P)=PMF.pure 1 := (law 0).symm.trans (same.trans (law 1))
  have mem : (0:F P)∈(PMF.pure (1:F P)).support := eqn ▸ (PMF.mem_support_pure_iff ..).2 rfl
  exact zero_ne_one ((PMF.mem_support_pure_iff ..).1 mem)

end Foundations.ThresholdBLSShamir
