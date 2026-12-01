import Definitions.Def_Foundations_ParallelReplyFold
import Definitions.Def_Foundations_ParallelReplyRelay

/-! One fixed-mask inner-oracle machine returns the complete PMAC tag to its adaptive caller. -/
namespace Foundations.ParallelInnerTag
open SigabaNeo Cslib PrefixCBCExpansion HashComposeMachineView
open ParallelRuntimeVector (host bytes)
def cap (T n L : ℕ) := T+n*L+1
noncomputable def post (T n L : ℕ) (E : Machine) := ParallelReplyFold.machine n L (cap T n L) E
noncomputable def machine (w p k n L : ℕ) (E : Machine) (A : Machine 1) :=
  ParallelInnerRuntime.machine w p k n L (ParallelReplyRelay.machine (post A.time n L E) A (L*n))
noncomputable def oracle (w p k n L T : ℕ) (E : Machine) (f : W → W) :=
  ParallelReplyRelay.oracle (post T n L E) (L*n) (host (bytes (2*w) n (f ∘ ParallelOffsetCompiler.code w p k) L))
theorem run (w p k n L : ℕ) (E : Machine) (A : Machine 1) (f : W → W) (width : ∀ x,(f x).length≤n) (x : W) :
    (machine w p k n L E A).runWith (host f) x ()=A.runWith (oracle w p k n L A.time E f) x () := by
  rw [machine,(ParallelInnerRuntime.masked _ _ _ _ _ _ f width x).2,ParallelReplyRelay.run]
  rfl
theorem reply {p L n : ℕ} [NeZero p] (w T : ℕ) (hw : 0<w) (hn : 0<n) (room : 2*p≤2^w)
    (idx : Fin L ↪ ZMod p) (k : ZMod p) (E : Machine) (f : Block w → Block n) (g : Block n → Block n)
    (outer : ∀ z,E.run (PRF.funWord z)=PMF.pure (PRF.funWord (g z))) (q : ParallelMACGame.Msg p L)
    (limit : ((HashIndexedXor.positions q).toList.flatMap (ParallelRuntimeTag.packet w idx)).length≤T) :
    let raw := (HashIndexedXor.positions q).toList.flatMap (ParallelRuntimeTag.packet w idx)
    let inner := fun y => PRF.funWord (f (PRF.wordFun w y))
    oracle w p k.val n L T E inner (0,raw) ()=
      PMF.pure (PRF.funWord (g (ParallelMACGame.hash (f ∘ ParallelMessageTag.address w idx k) q)),()) := by
  classical
  let xs := (HashIndexedXor.positions q).toList
  let raw := xs.flatMap (ParallelRuntimeTag.packet w idx)
  let ys := xs.map (f ∘ ParallelMessageTag.address w idx k)
  have count : ys.length≤L := by simpa [ys,xs] using HashIndexedXor.position_count q
  have len : (ys.flatMap PRF.funWord).length≤L*n := by
    rw [List.flatMap_def,CBC.length_flatten_of n _ (by intro y hy;obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy;apply PRF.funWord_length)]
    simpa using Nat.mul_le_mul_right n count
  have eq := ParallelInnerRuntime.canonical w n hw room idx k f q
  have hit : bytes (2*w) n ((fun y => PRF.funWord (f (PRF.wordFun w y))) ∘ ParallelOffsetCompiler.code w p k.val) L raw=ys.flatMap PRF.funWord := by
    simpa [ys,xs,raw,List.flatMap_map,Function.comp_def] using eq
  simp only [oracle,ParallelReplyRelay.oracle,host,PMF.pure_bind]
  rw [hit,List.take_of_length_le len]
  have score := ParallelReplyFold.tag hn L (cap T n L) E g outer ys raw
    (by unfold cap;rw [Nat.mul_comm n L];omega) (by unfold cap;change raw.length≤T at limit;omega) count
  rw [show (post T n L E).run _=_ from score,PMF.pure_map]
  simp [ys,xs,ParallelMACGame.hash,HashIndexedXor.sumHom]
theorem cost (w p k n L : ℕ) (E : Machine) (A : Machine 1) :
    let P := post A.time n L E
    let D := ParallelReplyRelay.machine P A (L*n)
    let V := ParallelRuntimeVector.machine (2*w) n L D
    let M := ParallelOffsetCompiler.evaluator w p k
    let H := ParallelRuntimeVector.port D.time (2*w) n L
    (machine w p k n L E A).cost≤KeyedMachineRelay.overhead M V.time M.time n*
      ((InlineFwd.fwdFactor0 (fun _ : Fin 1 => H) H.time (L*n) 0*InlineFwd.wsFactor 0)*
        (ParallelReplyRelay.factor P A.time (L*n)*A.cost)) := by
  intro P D V M H
  exact (ParallelInnerRuntime.masked w p k n L D (fun _ => []) (by simp) []).1.trans
    (Nat.mul_le_mul_left _ ((ParallelRuntimeVector.budget (2*w) n L D).trans
      (Nat.mul_le_mul_left _ (ParallelReplyRelay.cost P A (L*n)))))
end Foundations.ParallelInnerTag
