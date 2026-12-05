import Definitions.Def_Foundations_BLSAggregateWire
import Definitions.Def_Foundations_GQExtractCost

/-! # Invert the selected aggregate-row count on tape, including a zero count -/
namespace Foundations.BLSAggregateInverse
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing ShamirRoot RSAHashStages RSAHashWires

def exponent (q : ℕ) := 2*q-3

theorem fermat (q : ℕ) (hp : q.Prime) (a : ZMod q) : a^exponent q = a⁻¹ := by
  letI : Fact q.Prime := ⟨hp⟩
  have hq := hp.two_le
  by_cases hz : a=0
  · rw [hz,zero_pow (by unfold exponent;omega),inv_zero]
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_succ,show exponent q+1=(q-1)+(q-1) by unfold exponent;omega,pow_add,
    ZMod.pow_card_sub_one_eq_one hz,one_mul]

def arguments (w q : ℕ) := tuple [.literal (toBits w q),.literal (toBits w 1),.reg 0,.literal (toBits (w+1) (exponent q))]
noncomputable def power (w q : ℕ) : Stage :=
  ⟨AccumulatorPower.machine w (w+1),RSATDF.FSI.costF*(w+(w+1)+1)^4,AccumulatorPower.cost ..⟩
noncomputable def machine (w q : ℕ) := seq (route [w] (arguments w q)) (power w q)

theorem run (w q d : ℕ) (hp : q.Prime) (hw : q<2^w) (hd : d<q) :
    (machine w q).M.run (encodeTuple [toBits w d]) =
      PMF.pure (encodeTuple [toBits w ((d : ZMod q)⁻¹).val]) := by
  letI : Fact q.Prime := ⟨hp⟩
  have hr := route_run [w] (arguments w q) [toBits w d] (by simp)
  have ready : _ = PMF.pure (AccumulatorPower.input w (w+1) q 1 d (exponent q)) := hr.trans
    (by simp [arguments,AccumulatorPower.input,eval_tuple,eval])
  rw [machine,followed _ _ _ _ ready]
  change (AccumulatorPower.machine w (w+1)).run _ = _
  have he : exponent q<2^(w+1) := by unfold exponent;rw [pow_succ];omega
  rw [AccumulatorPower.run_machine _ _ _ _ _ _ hw hp.one_lt hd he,one_mul,←fermat q hp]
  rw [←Nat.cast_pow,ZMod.val_natCast]

open MerkleBounds in
theorem uniform : ∃ K e : ℕ,∀ w q,
    (machine w q).M.cost ≤ K*(w+1)^e := by
  let sz (x : ℕ × ℕ) := x.1
  have w : Poly sz Prod.fst := linear (by intro i;unfold sz;omega)
  have arg : Poly sz (fun i => (route [i.1] (arguments i.1 i.2)).bound) := by
    apply GQCost.rt
    · simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,Nat.add_zero]
      exact ((const 2).mul w).add (const 1)
    · simp [arguments,tuple,width]
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have pow : Poly sz (fun i => (power i.1 i.2).bound) :=
    (const _).mul (((w.add (w.add (const 1))).add (const 1)).pow 4)
  obtain ⟨K,e,h⟩ := GQCost.sqStage arg pow
  exact ⟨K,e,fun w q => (Stage.cost _).trans (h (w,q))⟩

end Foundations.BLSAggregateInverse
