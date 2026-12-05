import Definitions.Def_Foundations_ThresholdVESSLinearTape

/-! Cost of producing all normalized modular VESS statement coordinates
from the public board by a shared matrix worker, including its exponent roster. -/
set_option maxHeartbeats 2000000
namespace Foundations.ThresholdVESSLinearCost
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot MerkleBounds GQCost ThresholdVESSLinearTape
structure Inputs where
  q : ℕ
  P : ℕ
  m : ℕ
  n : ℕ
  w : ℕ
  b : ℕ
  [prime : Fact q.Prime]
  A : Fin m → Fin n → ZMod q
attribute [instance] Inputs.prime
def size (i : Inputs) := i.m+i.n+i.w+i.b

theorem cat_bound (N : ℕ) (ks : List ℕ) (es : List Expr) (w : ℕ) (h : ∀ e∈es,width N ks e≤w) :
    width N ks (catWords es)≤es.length*w := by
  induction es with
  | nil => simp [catWords,width]
  | cons e es ih =>
    simpa [catWords,width,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (h e (by simp)) (ih (fun x hx => h x (by simp [hx])))
theorem tuple_bound (N : ℕ) (ks : List ℕ) (es : List Expr) (w : ℕ) (h : ∀ e∈es,width N ks e≤w) :
    width N ks (tuple es)≤es.length*(2*w+1) := by
  induction es with
  | nil => simp [tuple,width]
  | cons e es ih =>
    change 2*width N ks e+1+_≤(es.length+1)*(2*w+1)
    rw [Nat.add_mul,one_mul,add_comm (es.length*_)]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (h e (by simp))) 1) (ih (fun x hx => h x (by simp [hx])))

theorem routing (w m n : ℕ) :
    width (bytes [w*n]) [w*n] (tuple (List.ofFn (args (n:=n) w : Fin m → Expr)))≤limit w n m := by
  unfold limit
  apply (tuple_bound _ _ _ (m*n*w) ?_).trans_eq (by simp)
  intro e he;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  unfold args
  apply (cat_bound _ _ _ w ?_).trans_eq (by simp)
  intro e he;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
  split
  · exact Nat.min_le_left _ _
  · simp [width]

theorem uniform : ∃ K a : ℕ,∀ i : Inputs,(machine i.P i.w i.b i.A).cost≤K*(size i+1)^a := by
  change Poly size _
  have n : Poly size Inputs.n := linear (by intro i;unfold size;omega)
  have m : Poly size Inputs.m := linear (by intro i;unfold size;omega)
  have w : Poly size Inputs.w := linear (by intro i;unfold size;omega)
  have b : Poly size Inputs.b := linear (by intro i;unfold size;omega)
  have len (w b j : ℕ) {q : ℕ} (es : Fin j → ZMod q) :
      ThresholdPowerProductTape.count w (ThresholdElGamalInterpolationTape.powers b j es)=j*(2*w+b+5)+1 := by
    induction j with
    | zero => simp [ThresholdElGamalInterpolationTape.powers,ThresholdPowerProductTape.count]
    | succ j ih =>
      simp only [ThresholdElGamalInterpolationTape.powers,List.ofFn_succ,ThresholdPowerProductTape.count,length_toBits]
      change _+ThresholdPowerProductTape.count w (ThresholdElGamalInterpolationTape.powers b j (fun i => es i.succ))=_
      rw [ih];ring
  have work : Poly size (fun i => (ThresholdPowerProductTape.machine i.w i.P (exps i.b i.A)).cost) := by
    have pc : Poly size (fun i => 100000000000000000000000000*((i.m*i.n)*i.w+
        (2*i.w+3+((i.m*i.n)*(2*i.w+i.b+5)+1))+10)^5) := by
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
    apply pc.of_le
    intro i
    have h := ThresholdPowerProductTape.cost i.w i.P (exps i.b i.A)
    have countEq : ThresholdPowerProductTape.count i.w (exps i.b i.A)=(i.m*i.n)*(2*i.w+i.b+5)+1 := len i.w i.b _ _
    have lengthEq : (exps i.b i.A).length=i.m*i.n := List.length_ofFn
    rw [lengthEq,ThresholdPowerProductTape.work,countEq] at h
    exact h
  have room : Poly size (fun i => limit i.w i.n i.m) := by
    unfold limit
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have routeP : Poly size (fun i => (route [i.w*i.n] (tuple (List.ofFn (args (n:=i.n) i.w : Fin i.m → Expr)))).bound) := by
    apply rt _ _ ?_ (room.of_le (fun i => routing i.w i.m i.n))
    simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have idP := ((MerkleBounds.const GGMHM.KM).mul (((m.mul (((MerkleBounds.const 2).mul w).add (MerkleBounds.const 1))).add (MerkleBounds.const 2)).pow 2)).of_le
    (fun i => GGMHM.cost_idM_le (i.m*(2*i.w+1)))
  exact GenericThresholdSig.KeyGenTape.seqCost (routeP.of_le (fun _ => Stage.cost _))
    (GenericThresholdSig.BlameTape.map_cost work idP room m)

end Foundations.ThresholdVESSLinearCost
