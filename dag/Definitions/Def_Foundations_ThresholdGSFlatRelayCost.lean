import Definitions.Def_Foundations_ThresholdGSFlatRelay

namespace Foundations.ThresholdGSFlatRelayCost
open SigabaNeo MerkleBounds CSM MRoutine EtMR ThresholdGSFlatRelay NonceRouteWorkspace
noncomputable def scale (P : Processors) (T L : ℕ) :=
  let B := cap P T L
  2+T+L+B+4*nn (carrier B)+4+(headM B).cost+∑ o,(tailM B (P o)).cost

theorem cost (P : Processors) (A : Machine 2) (L : ℕ) : (machine P A L).cost ≤
    RedJointCost.factorFor 2 2*(2*scale P A.time L)^20*A.cost := by
  let T := A.time
  let B := cap P T L
  let Y := scale P T L
  have tail (o : Fin 2) := Finset.single_le_sum (f:=fun i => (tailM B (P i)).cost) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  have h (o : Fin 2) : (ports P T L o).time≤1000000*Y^2 ∧ Fintype.card (ports P T L o).State≤1000000*Y^2 := by
    have t := tail o
    apply RedJointCost.exchange (carrier B) o (Mc P B) (headM B) (tailM B (P o)) (head_fit ..) (tail_fit ..) T L _
    all_goals dsimp [Y,scale,space,B] at *;omega
  have sm := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i).1)
  have cl : clock P T L ≤ 1000000*(2*Y)^2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sm
    unfold clock;nlinarith
  have pow : 3^tapes P B ≤ 2*Y := by
    unfold tapes
    rcases max_choice (headM B).tapes (max (tailM B (P 0)).tapes (tailM B (P 1)).tapes) with h|h
    · rw [h];exact (pow_tapes_le _).trans (by dsimp [Y,scale,B];omega)
    · rw [h];rcases max_choice (tailM B (P 0)).tapes (tailM B (P 1)).tapes with t|t <;> rw [t] <;>
        exact (pow_tapes_le _).trans (by have := tail 0;have := tail 1;dsimp [Y,scale,B] at *;omega)
  have fac := RedJointCost.factorFor_le (ports P T L) (clock P T L) B (2*Y)
    (by dsimp [Y,scale];omega) pow (fun o => (h o).2.trans (by gcongr <;> omega)) cl (by dsimp [B,Y,scale];omega)
  exact (InlineFwd.cost_fwdMachine_le _ A [] _ _).trans (Nat.mul_le_mul_right _ fac)

structure Inputs where
  P : Processors
  A : Machine 2
  L : ℕ
def size (i : Inputs) := i.A.cost+i.L+(i.P 0).cost+(i.P 1).cost
theorem uniform : ∃ K d : ℕ,∀ i : Inputs,(machine i.P i.A i.L).cost≤K*(size i+1)^d := by
  change Poly size _
  have a : Poly size (fun i => i.A.cost) := linear (by intro i;unfold size;omega)
  have t := a.of_le (fun i => (show i.A.time ≤ i.A.cost by unfold Machine.cost;omega))
  have l : Poly size Inputs.L := linear (by intro i;unfold size;omega)
  have p (o : Fin 2) : Poly size (fun i => (i.P o).cost) := by
    rcases Fin.eq_zero_or_eq_succ o with h|⟨j,h⟩
    · subst o;apply linear;intro i;unfold size;omega
    · have e : o=1 := by rw [h,Subsingleton.elim j 0];rfl
      rw [e];apply linear;intro i;unfold size;omega
  have b : Poly size (fun i => cap i.P i.A.time i.L) := by
    unfold cap; simp only [Fin.sum_univ_two]
    have pt (o) := (p o).of_le (fun i => (i.P o).time_le_cost)
    exact (((t.add l).add ((pt 0).add (pt 1))).add (const 10))
  have hd := ThresholdBatchTransaction.prepare_cost (((const GGMHM.KM).mul ((b.add (const 2)).pow 2)).of_le
    (fun i => GGMHM.cost_idM_le (cap i.P i.A.time i.L))) b
  have tl (o) := GenericThresholdSig.KeyGenTape.seqCost
    (((const GGMHM.KM).mul (((const 200).mul (b.add (const 1))).pow 2)).of_le (fun i => ThresholdExchangePackets.cost (cap i.P i.A.time i.L) .reply))
    (GenericThresholdDec.UniformCost.carry (p o) (((const 20).mul b).add (const 10)))
  have y : Poly size (fun i => scale i.P i.A.time i.L) := by
    unfold scale;simp only [Fin.sum_univ_two]
    have hnn := ((const (nn (carrier 0))).add ((const 4096).mul b)).of_le (fun i => (width_eq (cap i.P i.A.time i.L)).le)
    have left := (((const 2).add t).add l).add b
    have right := ((left.add ((const 4).mul hnn)).add (const 4)).add hd
    exact right.add ((tl 0).add (tl 1))
  exact (((const (RedJointCost.factorFor 2 2)).mul (((const 2).mul y).pow 20)).mul a).of_le (fun i => cost i.P i.A i.L)

end Foundations.ThresholdGSFlatRelayCost
