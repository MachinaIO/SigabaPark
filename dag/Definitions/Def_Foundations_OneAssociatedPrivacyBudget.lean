import Definitions.Def_Foundations_OneAssociatedPrivacyInline

/-! Public bounds for the one-channel cipher observer. The two host ports
share the padded tape bank and their clocks are both charged. -/
namespace Foundations.OneAssociatedPrivacyBudget
open SigabaNeo Cslib Turing CSM EtMR HashSignS NonceRouteWorkspace OneAssociatedGame
open OneAssociatedPrivacyExchange (scale span)
open OneAssociatedPrivacyInline (carrierM handlers)
noncomputable def glue (p : Params) (N : ℕ) := GGMHM.KM*(1024*(N+1)+OneAssociatedSigningCost.tests (OneAssociatedAdmission.casesFor p))^2
noncomputable def z (p : Params) (T R N : ℕ) (I : Impl MAC.sig) :=
  4*(nn (carrier 0)+4096*N)+4+glue p N+OneAssociatedPrivacyReply.budget N (I.machine MAC.Alg.sign).cost+T+R+1
noncomputable def work (p : Params) (T R N : ℕ) (I : Impl MAC.sig) :=
  let Z := z p T R N I
  2*(Z+OneAssociatedSigningCost.work p T (100*(Z+1)^2) R (span T R (I.machine MAC.Alg.sign).time)+span T R (I.machine MAC.Alg.sign).time+1)
theorem padded_cost (a Z : ℕ) (h : 3^a≤Z) : (padM a).cost≤100*(Z+1)^2 := by
  have small : a≤3^a := by
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ];have := Nat.one_le_pow a 3 (by decide);omega
  change 0+6*1*3^a*3^0*(4+4*a+4*0+Nat.size 0+Nat.size 1)≤_
  norm_num
  nlinarith [Nat.mul_le_mul h (small.trans h),Nat.zero_le (Z^2)]
theorem cost (p : Params) (I : Impl MAC.sig) (k : W) (A : Machine 2) (R : ℕ) :
    (OneAssociatedPrivacyInline.machine p I k A R).cost≤RedJointCost.factorFor 2 1*
      (work p A.time R (scale p A.time R I k) I)^20*A.cost := by
  let T := A.time
  let N := scale p T R I k
  let P := OneAssociatedPrivacyRequest.machine p N
  let S := OneAssociatedPrivacyReply.machine N p.mac I k
  let M := padded P S
  let C := carrier N
  let U := span T R (I.machine MAC.Alg.sign).time
  let Z := z p T R N I
  let m := 100*(Z+1)^2
  let D := OneAssociatedSigningCost.work p T m R U
  let Y := work p T R N I
  let H := handlers p T R I k
  have eq : nn C=nn (carrier 0)+4096*N := width_eq N
  have pp : P.cost≤glue p N := OneAssociatedPrivacyRequest.cost .. 
  have ss : S.cost≤OneAssociatedPrivacyReply.budget N (I.machine MAC.Alg.sign).cost := OneAssociatedPrivacyReply.cost ..
  have size : 4*nn C+4+P.cost+S.cost≤Z := by dsimp only [Z,z];rw [eq];omega
  have hT : T≤Z := by dsimp [Z,z];omega
  have hk : 3^(max P.tapes S.tapes)≤Z := by
    rcases le_total P.tapes S.tapes with h|h
    · rw [max_eq_right h];have := EtMR.pow_tapes_le S;omega
    · rw [max_eq_left h];have := EtMR.pow_tapes_le P;omega
  have exchange := RedJointCost.exchange C (ops:=1) 0 M P S (pad_left ..) (pad_right ..) T R (4*nn C+4+P.cost+S.cost) Z false
    (by omega) (by omega) hT size (by omega) (by omega)
  have hh := OneAssociatedSigningCost.bounds p T R U M m (padded_cost _ _ hk)
  let F := OneAssociatedSigningInline.handlers p M T R U
  have dsize : Fintype.card (OneAssociatedDenialPort.handler p M T U).State≤1000000*D^2 := hh.1 1
  have dtime : (OneAssociatedDenialPort.handler p M T U).time≤1000000*D^2 :=
    (Finset.single_le_sum (s:=Finset.univ) (fun i _ => Nat.zero_le ((F i).time)) (Finset.mem_univ (1:Fin 2))).trans hh.2
  have y : Y=2*(Z+D+U+1) := rfl
  have st : ∀ i,Fintype.card (H i).State≤1000000*Y^2 := by
    intro i;fin_cases i
    · exact exchange.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : Z≤Y) 2))
    · exact dsize.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : D≤Y) 2))
  have clock : (∑ i,(H i).time)≤1000000*Y^2 := by
    rw [Fin.sum_univ_two]
    apply (Nat.add_le_add exchange.1 dtime).trans
    rw [y];nlinarith [Nat.zero_le (Z*D),Nat.zero_le (Z*U),Nat.zero_le (D*U)]
  apply (InlineFwd.cost_fwdMachine_le H A [] _ _).trans
  exact Nat.mul_le_mul_right _ (RedJointCost.factorFor_le (k:=max P.tapes S.tapes) H _ U Y (by omega) (hk.trans (by omega)) st clock (by omega))
end Foundations.OneAssociatedPrivacyBudget
