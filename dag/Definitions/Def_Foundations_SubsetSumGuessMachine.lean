import Definitions.Def_Foundations_MachineLoop
import Definitions.Def_Foundations_SubsetSumReplay
import Definitions.Def_Foundations_SubsetSumListMachine

/-! Turn the observer's actual acceptance word into the signed guess bit. -/
namespace Foundations.SubsetSumGuessMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open SubsetSumProjection

def prog (b flip : Bool) : Prog 4 := putW 1 [true] ⨾ .prim (.eq 0 1 2) ⨾
  .ifBit 2 (putW 3 [decode b true ^^ flip]) (putW 3 [decode b false ^^ flip])
noncomputable def finish (b flip : Bool) (T : ℕ) := (prog b flip).toMachine 0 3 T
theorem shape (b flip : Bool) : (prog b flip).LoopFree ∧ (prog b flip).CoinFree := by
  refine ⟨⟨loopFree_putW ..,trivial,loopFree_putW ..,loopFree_putW ..⟩,?_⟩
  simp [prog,CoinFree,coinFreeB,putW]
  <;> rfl

theorem finish_law (b flip : Bool) (T : ℕ) (u : List Bool) (h : u.length≤T) :
    (finish b flip T).run u = PMF.pure [decode b (decide (u=[true])) ^^ flip] := by
  rw [finish,run_toMachine _ (ElGamalM.wf_of_lf _ (shape ..).1) _ _ _ _ h,law_eq_run_of_coinFree _ (shape ..).2,PMF.pure_map]
  by_cases eq : u=[true] <;> simp [prog,run_seq,run_ifBit,run_prim,Prim.apply,run_putW,inputStore,hd,eq]
theorem finish_cost (b flip : Bool) (T : ℕ) : (finish b flip T).cost≤NextBitForward.adapterBudget 4 T 8 :=
  NextBitForward.adapter_cost _ (shape ..).1 _ _ _ _ (by simp [prog,pcount])

noncomputable def machine (A : Machine) (cs : List Bool) (b flip : Bool) :=
  (SubsetSumReplay.machine A cs).andThenLin (finish b flip cs.length)
theorem law (A : Machine) (cs : List Bool) (b flip : Bool) (x : List Bool) :
    (machine A cs b flip).run x =
      PMF.pure [decode b (decide (SubsetSumReplay.output A cs x=[true])) ^^ flip] := by
  have h := MLoop.length_le_time_of_mem_run (SubsetSumReplay.machine A cs) x (SubsetSumReplay.output A cs x)
    (by simp [SubsetSumReplay.law_machine])
  rw [machine,Machine.run_andThenLin,SubsetSumReplay.law_machine,PMF.pure_bind]
  exact finish_law b flip cs.length _ h

def budget (A : Machine) (T : ℕ) := 500000*SubsetSumReplay.budget A T*NextBitForward.adapterBudget 4 T 8
theorem cost (A : Machine) (cs : List Bool) (b flip : Bool) : (machine A cs b flip).cost ≤ budget A cs.length :=
  (Machine.cost_andThenLin_le_mul ..).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (SubsetSumReplay.cost ..).le) (finish_cost ..))

end Foundations.SubsetSumGuessMachine
