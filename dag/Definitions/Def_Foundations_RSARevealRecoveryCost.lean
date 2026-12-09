import Definitions.Def_Foundations_RSARevealLayoutCost
import Definitions.Def_Foundations_GQExtractCost
/-! # Physical RSA quotient and factor recovery have uniform polynomial cost
Both branches are accounted for, including their allocated response bounds.
The Miller–Rabin bases are parameters of the existing fixed-width key circuit. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace Foundations.RSARevealRecoveryCost
open SigabaNeo SigabaNeo.Lattices.Algo RSARevealInverterCost RSARevealLayoutCost
open MerkleBounds ShamirRoot RSAHashStages RSAHashWires RSATDF RSATDF.MachCommon
open GQCost (rt sv sqStage)
private theorem cut {f g : Arg → ℕ} (h : Q f) : Q (fun x => f x-g x) := h.of_le (fun _ => Nat.sub_le ..)
private theorem gcd : Q (fun x => (RSAHashPost.gcdStage (w x)).bound) := GQExtractCost.inv widths.1

private theorem factor : Q (fun x => (RSAHashFactorBranch.algorithm x.rp x.bs 0).bound) := by
  have hw:=widths.1
  have hl : Q (fun x => x.rp.primeBits) := hw.of_le (fun x => by unfold w;omega)
  have hd : Q (fun x => dWidth x.rp) := hw.add widths.2.2.1
  have div : Q (fun x => (RSAHashFactorBranch.division (w x)).bound) := by
    unfold RSAHashFactorBranch.division ShamirQuotient.bound ShamirQuotient.width ShamirQuotient.states ShamirQuotient.count
    dsimp only;with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have key : Q (fun x => (RSAHashFactorBranch.keygen x.rp x.bs).bound) := by
    unfold RSAHashFactorBranch.keygen RSAHashFactorKey.budget RSAHashUnitMachine.invBudget
    dsimp only;with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have pow : Q (fun x => (RSAHashFactorBranch.power (w x) (dWidth x.rp)).bound) := by
    apply sqStage _ (GQExtractCost.ub hw);change Q (fun x => FSI.costF*(w x+dWidth x.rp+1)^4);with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  unfold RSAHashFactorBranch.algorithm
  apply sqStage (sv _ _ _ ?_ ?_ div) (sqStage (sv _ _ _ ?_ ?_ key) (sqStage (rt _ _ ?_ ?_) pow))
  all_goals simp only [RSAHashFactorBranch.sizes,RSAHashFactorBranch.qarg,RSAHashFactorBranch.karg,
    RSAHashFactorBranch.powerArg,RSAHashFactorBranch.sklen,tuple,width,bytes,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
  all_goals first | exact hw.add (hw.of_le (fun _ => min_le_left ..)) | exact (hl.of_le (fun _ => min_le_left ..)).add (hl.of_le (fun _ => min_le_left ..)) | skip
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow | apply cut

private theorem divisor : Q (fun x => (RSARevealDivisor.machine x.rp x.bs).bound) := by
  have hw:=widths.1
  have hl : Q (fun x => x.rp.primeBits) := hw.of_le (fun x => by unfold w;omega)
  unfold RSARevealDivisor.machine
  apply sqStage (sv _ _ _ ?_ ?_ gcd) (sqStage (rt _ _ ?_ ?_) factor)
  all_goals simp only [RSARevealDivisor.layout,RSARevealDivisor.frame,tuple,width,bytes,List.sum_cons,
    List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem recovery : Q (fun x => (RSARevealRecovery.machine x.rp x.bs).M.cost) := by
  have hw:=widths.1
  have hl : Q (fun x => x.rp.primeBits) := hw.of_le (fun x => by unfold w;omega)
  have hK:=((const 2).mul hw).add (const 2)
  apply Poly.of_le _ (fun (x : Arg) => (RSARevealRecovery.machine x.rp x.bs).cost)
  unfold RSARevealRecovery.machine RSARevealRecovery.unit RSARevealRecovery.nonunit
  apply sqStage (sv _ _ _ ?_ ?_ gcd) (sqStage (sv _ _ _ ?_ ?_ (GQExtractCost.df true hK))
    (GQExtractCost.branchP ?_ (sqStage (rt _ _ ?_ ?_) (GQCost.signed_bound hw (const 1)))
      (sqStage (rt _ _ ?_ ?_) divisor)))
  all_goals simp only [RSARevealRecovery.ks,RSARevealRecovery.headKs,RSARevealRecovery.quotient,tuple,width,bytes,
    List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,length_toBits]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
end Foundations.RSARevealRecoveryCost
