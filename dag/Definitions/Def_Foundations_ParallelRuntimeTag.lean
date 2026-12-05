import Definitions.Def_Foundations_ParallelRuntimeFold

/-! Runtime PMAC evaluation over the serialized occupied positions of a message. -/
namespace Foundations.ParallelRuntimeTag
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion HashComposeMachineView
open HashIndexedXor (positions)
open ParallelOffsetRelay (word)
open ParallelMessageTag (address)
open ParallelRuntimeFold (cap)
open ParallelRuntimeStages (first finish next)
def packet {p L : ℕ} [NeZero p] (w : ℕ) (index : Fin L ↪ ZMod p) (z : Fin L × ZMod p) :=
  word w (index z.1)++word w z.2

noncomputable def inner (w p k : ℕ) (H : Machine) :=
  (ParallelOffsetCompiler.evaluator w p k).andThenLin H
noncomputable def machine (w n p k L : ℕ) (H E : Machine) :=
  (ParallelRuntimeFold.machine (2*w) n L (inner w p k H)).andThenLin E

theorem law {p L : ℕ} [NeZero p] (w n : ℕ) (hw : 0<w) (room : 2*p≤2^w)
    (index : Fin L ↪ ZMod p) (k : ZMod p) (H E : Machine) (f : Block w → Block n)
    (g : Block n → Block n)
    (hashLaw : ∀ y,H.run y=PMF.pure (PRF.funWord (f (PRF.wordFun w y))))
    (outer : ∀ y,E.run (PRF.funWord y)=PMF.pure (PRF.funWord (g y)))
    (q : ParallelMACGame.Msg p L) :
    let xs := (positions q).toList
    (machine w n p k.val L H E).run (xs.flatMap (packet w index)) =
      PMF.pure (PRF.funWord (g (ParallelMACGame.hash (f ∘ address w index k) q))) := by
  classical
  let field := fun y => f (PRF.wordFun w (ParallelOffsetCompiler.code w p k.val y))
  have eval (y : W) : (inner w p k.val H).run y=PMF.pure (PRF.funWord (field y)) := by
    rw [inner,Machine.run_andThenLin,ParallelOffsetCompiler.eval,PMF.pure_bind,hashLaw]
  let xs := (positions q).toList
  have width : ∀ y∈xs.map (packet w index),y.length=2*w := by
    intro y hy
    obtain ⟨z,-,rfl⟩ := List.mem_map.mp hy
    simp [packet,word,Lattices.Algo.length_toBits,two_mul]
  have lim : (xs.map (packet w index)).length≤L := by simpa [xs] using HashIndexedXor.position_count q
  have val (z : Fin L × ZMod p) : field (packet w index z)=f (address w index k z) := by
    simp [field,packet,ParallelOffsetCompiler.canonical w hw room index k z,address]
  dsimp only
  rw [machine,Machine.run_andThenLin,List.flatMap_def,
    ParallelRuntimeFold.fold (2*w) L (by omega) _ field eval _ width lim,PMF.pure_bind,outer]
  simp [xs,List.map_map,Function.comp_def,val,ParallelMACGame.hash,HashIndexedXor.sumHom]

noncomputable def budget (w n p k L : ℕ) (H E : Machine) :=
  let d := 2*w
  let C := cap d n L
  let M := inner w p k H
  let R := next d C
  let Q := finish C
  let S := MLoop.loopStates M R Q L
  let cost := MLoop.loopTime M R Q (8*C+12) L +
    6*S*3^15*(M.descLen*R.descLen*Q.descLen)^2*(64+8*(M.tapes+R.tapes+Q.tapes)+S)
  500000*(500000*(first (n:=n) d C).cost*cost)*E.cost

theorem cost (w n p k L : ℕ) (H E : Machine) :
    (machine w n p k L H E).cost≤budget w n p k L H E := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  dsimp only [budget]
  gcongr
  apply (Machine.cost_andThenLin_le_mul ..).trans
  gcongr
  exact MLoop.cost_loopMachine_le ..
end Foundations.ParallelRuntimeTag
