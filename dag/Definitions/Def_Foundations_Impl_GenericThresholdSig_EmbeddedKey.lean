import Definitions.Def_Foundations_Impl_GenericThresholdSig_EagerSecurity

/-! # Embedding one ordinary challenge key at a fixed server index

The ordered prefix and suffix are independent samples. This coupling retains
the full adaptive forgery law, including the threshold setup view.
-/
namespace Foundations.GenericThresholdSig.SecurityTrace
open SigabaNeo

theorem split_iid (μ : PMF Key) (l r : ℕ) :
    iid μ (l+1+r) = μ.bind (fun target => (iid μ l).bind (fun pre =>
      (iid μ r).map (fun post => pre ++ target :: post))) := by
  induction l with
  | zero => simp [Nat.add_comm 1 r,iid]
  | succ l ih =>
    rw [show l+1+1+r = (l+1+r)+1 by omega,iid,ih]
    conv_rhs => simp only [iid,PMF.bind_map,Function.comp_apply]
    simp only [PMF.map_bind,PMF.bind_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,List.cons_append]
    rw [PMF.bind_comm μ μ]

theorem embedded_experiment (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (B : ℕ) (law : Laws p b S I B) (A : Machine 2) (j : Fin p.n) :
    experiment p I A = (Signature.keyGen b S).bind (fun target =>
      (iid (Signature.keyGen b S) j.val).bind (fun pre =>
        (iid (Signature.keyGen b S) (p.n-j.val-1)).bind (fun post =>
          eagerExperiment p I A (pack (pre ++ target :: post))))) := by
  rw [iid_experiment _ _ _ _ _ law A]
  have h : j.val+1+(p.n-j.val-1) = p.n := by omega
  have split := split_iid (Signature.keyGen b S) j.val (p.n-j.val-1)
  rw [h] at split
  rw [split,PMF.bind_bind]
  simp only [PMF.bind_bind,PMF.bind_map,Function.comp_def]
end Foundations.GenericThresholdSig.SecurityTrace
