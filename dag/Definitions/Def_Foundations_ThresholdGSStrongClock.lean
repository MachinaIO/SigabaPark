import Definitions.Def_Foundations_ThresholdGSStrongOrdinary

/-! # Uniform end-to-end clock for the ordinary physical GS reducer
The resource parameters include both processors on every channel, the
attacker, the public input width and the largest ordinary reply. -/
namespace Foundations.ThresholdGSStrongClock
open SigabaNeo SigabaNeo.Tape.Prog CSM MRoutine EtMR NonceRouteWorkspace MerkleBounds
open ROMStatefulDriver
abbrev F := Plan 6 3
noncomputable def processors (f : F) := ∑ i,((headM f i).cost+(tailM f i).cost)
noncomputable def size (f : F) (A : Machine 4) (nin out : ℕ) := processors f+A.cost+nin+out+1

theorem powers (f : F) (B : ℕ) (hh : ∀ i,(headM f i).cost≤B ∧ (tailM f i).cost≤B) :
    3^tapes f ≤ (B^2)^6 := by
  unfold ROMStatefulDriver.tapes
  rw [←Finset.prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ _i : Fin 6,B^2 := by
      apply Finset.prod_le_prod'
      intro i _
      rw [pow_add,pow_two]
      exact Nat.mul_le_mul ((pow_tapes_le _).trans (hh i).1) ((pow_tapes_le _).trans (hh i).2)
    _ = _ := by simp

noncomputable def scale (f : F) (D : Machine 6) (out : ℕ) :=
  let B:=width f D.time out []
  space B+D.time+out+B+100

theorem bound (f : F) (D : Machine 6) (out : ℕ) :
    (ROMStatefulDriver.machine f D out []).cost ≤
      RedJointCost.factorFor 6 3*(6*scale f D out+(scale f D out^2)^6)^20*D.cost := by
  let B := width f D.time out []
  let X := scale f D out
  let Y := 6*X+(X^2)^6
  have hB : B≤X := by dsimp [X,scale,B];omega
  have hX : 1≤X := by dsimp [X,scale,B];omega
  have hY : X≤Y := by unfold Y;omega
  have hV : space B≤X := by dsimp [X,scale,B];omega
  have hn : nn (carrier B)≤X := by dsimp [X,scale,B,space];omega
  have ht : D.time≤X := by dsimp [X,scale,B];omega
  have bc (i : Fin 6) := limits f i D.time out []
  have h (i : Fin 6) : (ports f D.time out [] i).time ≤ 1000000*X^2 ∧
      Fintype.card (ports f D.time out [] i).State≤1000000*X^2 := by
    cases tag : (f i).channel with
    | none =>
      simpa only [ports,tag] using RedJointCost.local_bound (carrier B) 3 (pad f) (headM f i) (bc i).2.2.1
        D.time (space B) X false hX hn ht hV ((bc i).1.trans hB)
    | some op =>
      simpa only [ports,tag] using RedJointCost.exchange (carrier B) op (pad f) (headM f i) (tailM f i)
        (bc i).2.2.1 (bc i).2.2.2 D.time out (space B) X false hX hn ht hV ((bc i).1.trans hB) ((bc i).2.1.trans hB)
  have pow := powers f X (fun i => ⟨(bc i).1.trans hB,(bc i).2.1.trans hB⟩)
  have times := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i).1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at times
  have six : 6*X≤Y := by unfold Y;omega
  have sum : clock f D.time out [] ≤ 1000000*Y^2 := by
    apply times.trans
    have rhs := Nat.pow_le_pow_left six 2
    nlinarith
  have fac := RedJointCost.factorFor_le (ports f D.time out []) (clock f D.time out []) B Y (by omega)
    (pow.trans (by unfold Y;omega)) (fun i => (h i).2.trans (by gcongr)) sum (by omega)
  exact (ROMStatefulDriver.cost f D out []).trans (Nat.mul_le_mul_right _ fac)

structure Inputs where
  f : F
  A : Machine 4
  nin : ℕ
  out : ℕ
noncomputable def measure (i : Inputs) := size i.f i.A i.nin i.out

theorem uniform : ∃ C d : ℕ,∀ i : Inputs,
    (ThresholdGSStrongOrdinary.reducer i.f i.A i.nin i.out).cost ≤ C*(measure i+1)^d := by
  change Poly measure _
  have ps : Poly measure (fun i => processors i.f) := linear (by intro i;unfold measure size;omega)
  have a : Poly measure (fun i => i.A.cost) := linear (by intro i;unfold measure size;omega)
  have n : Poly measure Inputs.nin := linear (by intro i;unfold measure size;omega)
  have l : Poly measure Inputs.out := linear (by intro i;unfold measure size;omega)
  have view : Poly measure (fun i => (headM i.f 4).cost) := ps.of_le (by
    intro i;have h := Finset.single_le_sum (f:=fun j => (headM i.f j).cost+(tailM i.f j).cost)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (4 : Fin 6));unfold processors;omega)
  let D := fun i : Inputs => ThresholdGSStrongOrdinary.client i.f i.A i.nin
  have df : Poly measure (fun i => InSubmit.subFactor i.nin * QFetchU.factor 4 0 (headM i.f 4).cost) := by
    unfold InSubmit.subFactor QFetchU.factor
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have dc : Poly measure (fun i => (D i).cost) := (df.mul a).of_le (by
    intro i
    exact (InSubmit.cost_submit_le ..).trans (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (QFetchU.machine_cost [] _ i.A)))
  have dt := dc.of_le (fun i => (show (D i).time ≤ (D i).cost by unfold Machine.cost;omega))
  have B : Poly measure (fun i => width i.f (D i).time i.out []) := by
    exact (((((dt.add l).add (MerkleBounds.const 0)).add ps).add (MerkleBounds.const 10)))
  have nnB := ((MerkleBounds.const (nn (carrier 0))).add ((MerkleBounds.const 4096).mul B)).of_le
    (fun i => (width_eq (width i.f (D i).time i.out [])).le)
  have sp := (((MerkleBounds.const 4).mul nnB).add (MerkleBounds.const 4)).add B
  have X : Poly measure (fun i => scale i.f (D i) i.out) := ((((sp.add dt).add l).add B).add (MerkleBounds.const 100))
  exact (((MerkleBounds.const (RedJointCost.factorFor 6 3)).mul
    ((((MerkleBounds.const 6).mul X).add ((X.pow 2).pow 6)).pow 20)).mul dc).of_le (fun i => bound i.f (D i) i.out)

end Foundations.ThresholdGSStrongClock
