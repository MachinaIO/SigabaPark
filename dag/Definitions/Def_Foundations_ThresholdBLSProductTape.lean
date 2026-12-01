import Definitions.Def_Foundations_ThresholdBLSMaskChoice
import Definitions.Def_Foundations_ThresholdPowerProductCost
import Definitions.Def_Foundations_ThresholdBLSShamirProduct

/-! Evaluate a Shamir masking slope on its public factors and a runtime coalition bitmap. -/
namespace Foundations.ThresholdBLSProductTape
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing ThresholdBLSLinear
open Cslib.Crypto.Protocols.SecretSharing
open ThresholdBLSMaskChoice (Entry)
variable {q : ℕ} [NeZero q]

def entry (w : ℕ) (x : ZMod q) : Entry := (toBits w x.val,toBits w (1 : ZMod q).val)

noncomputable def machine (w : ℕ) (xs : List (ZMod q)) :=
  (ThresholdBLSMaskChoice.machine (xs.map (entry w))).andThenLin
    (ThresholdPowerProductTape.machine w q (List.replicate xs.length [true]))

theorem prepare {ι : Type} (w : ℕ) (xs : List ι) (f : ι → ZMod q) (b : ι → Bool) :
    ThresholdBLSMaskChoice.select ((xs.map f).map (entry w)) (xs.map b)=
      ThresholdPowerProductTape.words w (xs.map (fun i => if b i then f i else 1)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : b i <;> simp [ThresholdBLSMaskChoice.select,entry,h,ThresholdPowerProductTape.words] at ih ⊢ <;> exact ih

theorem prod (xs : List (ZMod q)) :
    ThresholdPowerProductTape.product (List.replicate xs.length [true]) xs=xs.prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.replicate_succ,ThresholdPowerProductTape.product,ih]

theorem law {ι : Type} (w : ℕ) (hq : 1<q) (hw : 2*q≤2^w) (xs : List ι) (f : ι → ZMod q) (b : ι → Bool) :
    (machine w (xs.map f)).run (xs.map b)=
      PMF.pure (toBits w ((xs.map fun i => if b i then f i else 1).prod).val) := by
  let ys := xs.map (fun i => if b i then f i else 1)
  have len : ys.length=(xs.map f).length := by simp [ys]
  rw [machine,Machine.run_andThenLin,ThresholdBLSMaskChoice.law _ _ (by simp),PMF.pure_bind,
    prepare,ThresholdPowerProductTape.law hq hw _ ys (by simp [ys]),←len,prod]

theorem work_count (w n : ℕ) : ThresholdPowerProductTape.count w (List.replicate n [true])=n*(2*w+6)+1 := by
  induction n with
  | zero => simp [ThresholdPowerProductTape.count]
  | succ n ih => simp [List.replicate_succ,ThresholdPowerProductTape.count,ih,Nat.add_mul];omega

theorem table_size (w : ℕ) (xs : List (ZMod q)) :
    ThresholdBLSMaskChoice.size (xs.map (entry w))=xs.length*(w+w+8) := by
  induction xs with
  | nil => simp [ThresholdBLSMaskChoice.size]
  | cons x xs ih =>
    simpa [ThresholdBLSMaskChoice.size,entry,Nat.add_mul,add_comm,add_left_comm,add_assoc] using congrArg (fun n => w+w+8+n) ih

theorem cost (w : ℕ) (xs : List (ZMod q)) :
    (machine w xs).cost ≤ 500000*(1000000000000000000*(xs.length+xs.length*(w+w+8)+12)^3)*
      (100000000000000000000000000*(xs.length*w+(2*w+3+(xs.length*(2*w+6)+1))+10)^5) := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_left
    simpa [table_size] using ThresholdBLSMaskChoice.cost (xs.map (entry w))
  · simpa [ThresholdPowerProductTape.work,work_count] using ThresholdPowerProductTape.cost w q (List.replicate xs.length [true])

variable (P : Certified.Params) {N : ℕ} (p : Shamir.Params (F P) (Fin N))
noncomputable def row (w : ℕ) (i : Fin N) :=
  machine w ((List.finRange N).map (ThresholdBLSShamirProduct.factor P p i))

theorem slope (w : ℕ) (hw : 2*P.val.q≤2^w) (J : Finset (Fin N)) (denied : ¬Shamir.authorized p J) (i : Fin N) :
    (row P p w i).run (List.ofFn (fun j => decide (j∈J)))=
      PMF.pure (toBits w (ThresholdBLSEmbedding.slope P (ThresholdBLSShamir.matrix P p)
        (ThresholdBLSShamirProduct.direction P p J denied) i).val) := by
  have h := law w (Fact.out : P.val.q.Prime).one_lt hw (List.finRange N)
    (ThresholdBLSShamirProduct.factor P p i) (fun j => decide (j∈J))
  simp only [←List.ofFn_eq_map,Fin.prod_ofFn,decide_eq_true_eq] at h
  simpa [row,←List.ofFn_eq_map,ThresholdBLSShamirProduct.slope_product,Finset.prod_ite_mem] using h

end Foundations.ThresholdBLSProductTape
