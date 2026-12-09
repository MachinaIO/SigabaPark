import Definitions.Def_Foundations_ThresholdVESSEndpointFieldCost

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Foundations.ThresholdVESSEndpointCost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib MerkleBounds Yao.PrepWriter ShamirRoot
open ThresholdVESSSimSchedule ThresholdVESSWitnessTape
private def allowance (N d b : ℕ) := 30*((N*d+N+1)*(b+1)+d+10)
private theorem piece_bound {N d : ℕ} (b : ℕ) (j : Coin N d) : (piece b j).bound ≤ allowance N d b := by
  rcases j with ⟨⟨i,j⟩,l⟩|i
  · have h : (idx (Bit N d) (i,j)).val ≤ N*d := by simpa [count,Bit] using (idx (Bit N d) (i,j)).isLt.le
    have h' := Nat.mul_le_mul_right b h
    have hi := Nat.mul_le_mul_right b i.isLt.le
    have hj := j.isLt.le
    by_cases e : j.val<b <;> fin_cases l <;>
      simp [piece,e,slice,test,lit,length_toBits,allowance] <;> nlinarith
  · have hi := Nat.mul_le_mul_right b i.isLt.le
    simp [piece,slice,allowance]; nlinarith [Nat.zero_le (N*d*b), Nat.zero_le (N*d), Nat.zero_le (N*b)]
private theorem cat_bound (xs : List Writer) (v : ℕ) (h : ∀ a ∈ xs,a.bound≤v) :
    (concatenate xs).bound ≤ xs.length*v+1 := by
  induction xs with
  | nil => simp [concatenate,lit]
  | cons a xs ih =>
    have a' := h a (by simp)
    have b := ih (fun a ha => h a (by simp [ha]))
    simp only [concatenate,cat,List.length_cons,Nat.succ_mul]
    omega
private theorem selectF : Family (fun i D => select i.N i.d i.b D) := by
  intro g hg
  have h : P (fun i => (concatenate (List.ofFn fun j : Fin (count (Coin i.N i.d)) =>
      piece i.b ((idx _).symm j))).bound) := by
    apply ((coinP.mul ((const 30).mul (((((NP.mul dP).add NP).add (const 1)).mul (bP.add (const 1))).add dP |>.add (const 10)))).add (const 1)).of_le
    intro i
    simpa only [allowance,List.length_ofFn] using cat_bound (List.ofFn fun j : Fin (count (Coin i.N i.d)) => piece i.b ((idx _).symm j)) (allowance i.N i.d i.b) (fun a ha => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      exact piece_bound i.b _)
  unfold select Cascade.PacketRoute.route
  dsimp only [List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem witnessP : P (fun i => (ThresholdVESSWitnessTape.machine i.d i.b i.k i.x).bound) := by
  apply GQCost.sqStage (GQCost.sv _ _ _ ?_ ?_ ?_) (GQCost.sqStage (GQCost.sv _ _ _ ?_ ?_ ?_) (selectF _ ?_))
  all_goals
    try simp only [ThresholdGSFlatVector.dots,PrimeShamirTape.work,PrimeShamirTape.lineCost,
      SubsetSumVerifyTape.scanCount,RSAHashStages.bytes,RSAHashWires.width,count,Bit,Fintype.card_prod,Fintype.card_fin,
      List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    with_reducible repeat' first | exact NP | exact kP | exact dP | exact bP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem seedF : Family (fun i D => SigmaParallel.stage (ThresholdVESSSeedProver.machine i.P i.k i.d i.w i.b i.t i.salt D i.rows i.workspace i.hash.outLen i.x)) := by
  intro g hg
  exact useBound ((carryF VESSDealerRoutesLaunchP (fixedF _ fullP) (carryF VESSDealerRoutesDrawP (fixedF _ drawP)
    (chainF VESSDealerRoutesSplitRawP (carryF VESSDealerRoutesQueryP privHash (chainF VESSDealerRoutesSplitHashP
      (carryF VESSDealerRoutesRespondP (fixedF _ advanceP) VESSDealerRoutesFinishP)))))) g hg)
theorem prover_uniform : ∃ c k : ℕ, ∀ i : Inputs,
    (ThresholdVESSTotalProver.machine i.P i.k i.d i.w i.b i.t i.salt i.cap i.rows i.workspace i.hash i.x).cost ≤
    c*(size i+1)^k := by
  have good : P (fun i => (ThresholdVESSBoundedProver.machine i.P i.k i.d i.w i.b i.t i.salt i.cap i.rows i.workspace i.hash.outLen i.x).cost) :=
    useBound ((chainF (firstF (fixedF _ witnessP)) (chainF VESSBoundedProverSwapP seedF)) _ capP)
  apply (good.add (useBound (VESSTotalProverRejectP _ capP))).of_le
  intro i
  unfold ThresholdVESSTotalProver.machine
  dsimp only
  split <;> omega
end Foundations.ThresholdVESSEndpointCost
