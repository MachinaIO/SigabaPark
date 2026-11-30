import Definitions.Def_Foundations_PrefixCBCExpansion
import Definitions.Def_Foundations_ParallelTagSchedule
import Definitions.Def_Foundations_ParallelMACGame
import Definitions.Def_Foundations_ParallelOffsetCompiler

/-! # Whole-message PMAC evaluation for a public message and offset key
The emitted machine calls the inner oracle on every occupied block, XORs
all replies on tapes, and applies the supplied outer block evaluator. -/
namespace Foundations.ParallelMessageTag
open SigabaNeo Cslib Turing EncodedPRF PrefixCBCExpansion PRFOutputBlocks HashComposeMachineView
open HashIndexedXor (positions)
noncomputable def finish (b : PRF.Params) (t : ℕ) (E : Machine) :=
  (ParallelTagFold.machine (params 0 b t) b.outLen t).andThenLin E
noncomputable def machine (b : PRF.Params) (t : ℕ) (e : Fin t → Block b.inLen) (E : Machine) :=
  ParallelTagSchedule.red 0 b t e (finish b t E)
theorem schedule (b : PRF.Params) (t : ℕ) (e : Fin t → Block b.inLen) (E : Machine)
    (f : Block b.inLen → Block b.outLen) (x : W) :
    (machine b t e E).cost≤ParallelTagSchedule.factor 0 b t e *
      (500000*(ParallelTagFold.machine (params 0 b t) b.outLen t).cost*E.cost) ∧
    (machine b t e E).runWith (PRF.evalOracle b.inLen (PRF.applyFun f)) x () =
      (E.run (PRF.funWord (List.ofFn (f ∘ e)).sum)).map (·,()) := by
  refine ⟨(ParallelTagSchedule.red_cost ..).trans (Nat.mul_le_mul_left _ (Machine.cost_andThenLin_le_mul ..)),?_⟩
  rw [machine,ParallelTagSchedule.machine_run _ _ _ _ _ _ (by
    intro q h z hz
    simp only [PRF.applyFun,PMF.mem_support_pure_iff] at hz
    rw [hz];exact (PRF.funWord_length _).le) x,fixed_collect _ _ _ (by
      intro q h;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h;exact PRF.funWord_length _),PMF.pure_bind,finish,Machine.run_andThenLin]
  have eq : ((List.ofFn fun i => PRF.funWord (e i)).map fun x => PRF.funWord (f (PRF.wordFun b.inLen x))).flatten =
      (List.ofFn (f ∘ e)).flatMap PRF.funWord := by
    simp [List.flatMap_def,List.map_ofFn,Function.comp_def,PRF.wordFun_funWord]
  rw [eq,ParallelTagFold.machine_run _ _ _ rfl,PMF.pure_bind]

def address {p L : ℕ} [NeZero p] (w : ℕ) (index : Fin L ↪ ZMod p) (k : ZMod p)
    (z : Fin L × ZMod p) := PRF.wordFun w (ParallelOffsetRelay.word w (ParallelMaskPrime.offset index k z))

theorem whole {p L : ℕ} [NeZero p] (b : PRF.Params) (index : Fin L ↪ ZMod p) (k : ZMod p)
    (q : ParallelMACGame.Msg p L) (E : Machine) (f : Block b.inLen → Block b.outLen) (x : W) :
    let xs := (positions q).toList
    let e := fun i : Fin xs.length => address b.inLen index k (xs.get i)
    let M := machine b xs.length e E
    let h := ParallelMACGame.hash (f ∘ address b.inLen index k) q
    xs.length≤L ∧ M.cost≤ParallelTagSchedule.factor 0 b xs.length e *
      (500000*(ParallelTagFold.machine (params 0 b xs.length) b.outLen xs.length).cost*E.cost) ∧
    M.runWith (PRF.evalOracle b.inLen (PRF.applyFun f)) x ()=(E.run (PRF.funWord h)).map (·,()) := by
  classical
  dsimp only
  let xs := (positions q).toList
  let e := fun i : Fin xs.length => address b.inLen index k (xs.get i)
  have h := schedule b xs.length e E f x
  refine ⟨by simpa using HashIndexedXor.position_count q,h.1,?_⟩
  rw [h.2]
  have eq : List.ofFn (f ∘ e)=xs.map (f ∘ address b.inLen index k) := by
    exact List.ofFn_getElem_eq_map xs (f ∘ address b.inLen index k)
  rw [eq]
  simp [xs,ParallelMACGame.hash,HashIndexedXor.sumHom]
end Foundations.ParallelMessageTag
