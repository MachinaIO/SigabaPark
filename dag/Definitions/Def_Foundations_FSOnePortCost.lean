import Definitions.Def_Foundations_FSOnePortClient

/-! # Uniform cost of the adaptive one-port ROM tape assembly
The explicit cost charges the two prepare machines, resume machine, capped
working word, guest clock, and all control states and tape transition rows. -/
namespace Foundations.FSOnePortCost
open SigabaNeo MerkleBounds CSM MRoutine EtMR FSOnePortClient NonceRouteWorkspace
noncomputable def scale (K : Parts) (T : ℕ) := 2+T+K.room+4*nn (carrier (W K T))+4+(K.head 0).cost+(K.head 1).cost+K.tail.cost
theorem overhead (K : Parts) (A : Machine 2) : (machine K A).cost≤
    RedJointCost.factorFor 2 1*(2*scale K A.time)^20*A.cost := by
  let T := A.time
  let Y := scale K T
  have hc (o : Fin 2) : (K.head o).cost≤(K.head 0).cost+(K.head 1).cost := by
    fin_cases o
    · exact Nat.le_add_right ..
    · exact Nat.le_add_left ..
  have h (o : Fin 2) : (port K T o).time≤1000000*Y^2 ∧ Fintype.card (port K T o).State≤1000000*Y^2 := by
    unfold port
    apply RedJointCost.exchange
    all_goals have := hc o;have := (K.head o).time_le_cost;have := K.tail.time_le_cost;dsimp [Y,scale,budget];omega
  have sm := Finset.sum_le_sum (s:=Finset.univ) (fun o _ => (h o).1)
  have cl : clock K T≤1000000*(2*Y)^2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sm
    unfold clock;nlinarith
  let n := max (max (K.head 0).tapes (K.head 1).tapes) K.tail.tapes
  have pow : 3^n≤2*Y := by
    dsimp [n]
    rcases max_choice (max (K.head 0).tapes (K.head 1).tapes) K.tail.tapes with a|a
    · rw [a];rcases max_choice (K.head 0).tapes (K.head 1).tapes with b|b <;> rw [b] <;>
        exact (pow_tapes_le _).trans (by dsimp [Y,scale];omega)
    · rw [a];exact (pow_tapes_le _).trans (by dsimp [Y,scale];omega)
  have fac := RedJointCost.factorFor_le (port K T) (clock K T) K.room (2*Y)
    (by dsimp [Y,scale];omega) pow (fun o => (h o).2.trans (by gcongr <;> omega)) cl (by dsimp [Y,scale];omega)
  exact (InlineFwd.cost_fwdMachine_le _ A [] _ _).trans (Nat.mul_le_mul_right _ fac)

structure Input where
  K : Parts
  A : Machine 2
def size (i : Input) := i.A.cost+i.K.room+(i.K.head 0).cost+(i.K.head 1).cost+i.K.tail.cost
theorem uniform : ∃ C d : ℕ,∀ i : Input,(machine i.K i.A).cost≤C*(size i+1)^d := by
  change Poly size _
  have a : Poly size (fun i => i.A.cost) := linear (by intro i;unfold size;omega)
  have t := a.of_le (fun i => (show i.A.time ≤ i.A.cost by unfold Machine.cost;omega))
  have r : Poly size (fun i => i.K.room) := linear (by intro i;unfold size;omega)
  have w := (t.add r).add (const 1)
  have nnB := ((const (nn (carrier 0))).add ((const 4096).mul w)).of_le (fun i => (width_eq (W i.K i.A.time)).le)
  have g (o : Fin 2) : Poly size (fun i => (i.K.head o).cost) := by
    fin_cases o
    · change Poly size (fun i => (i.K.head 0).cost);exact linear (by intro i;unfold size;omega)
    · change Poly size (fun i => (i.K.head 1).cost);exact linear (by intro i;unfold size;omega)
  have v : Poly size (fun i => i.K.tail.cost) := linear (by intro i;unfold size;omega)
  have y : Poly size (fun i => scale i.K i.A.time) :=
    (((((((const 2).add t).add r).add ((const 4).mul nnB)).add (const 4)).add (g 0)).add (g 1)).add v
  exact (((const (RedJointCost.factorFor 2 1)).mul (((const 2).mul y).pow 20)).mul a).of_le (fun i => overhead i.K i.A)
end Foundations.FSOnePortCost
