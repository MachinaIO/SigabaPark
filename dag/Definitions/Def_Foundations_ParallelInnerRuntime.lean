import Definitions.Def_Foundations_ParallelRuntimeVector
import Definitions.Def_Foundations_ParallelRuntimeTag

/-! A fixed-mask PMAC inner reducer relays runtime vectors of indexed field elements. -/
namespace Foundations.ParallelInnerRuntime
open SigabaNeo Cslib
open ParallelRuntimeVector (host bytes)
open ParallelRuntimeQuery (W)
noncomputable def machine (w p k n L : ℕ) (A : Machine 1) :=
  ParallelOffsetCompiler.compiled w p k n (ParallelRuntimeVector.machine (2*w) n L A)
theorem masked (w p k n L : ℕ) (A : Machine 1) (g : W → W) (width : ∀ q,(g q).length≤n) (x : W) :
    let V := ParallelRuntimeVector.machine (2*w) n L A
    let M := ParallelOffsetCompiler.evaluator w p k
    (machine w p k n L A).cost ≤ KeyedMachineRelay.overhead M V.time M.time n*V.cost ∧
    (machine w p k n L A).runWith (host g) x () =
      A.runWith (host (bytes (2*w) n (g ∘ ParallelOffsetCompiler.code w p k) L)) x () := by
  let V := ParallelRuntimeVector.machine (2*w) n L A
  let e := ParallelOffsetCompiler.code w p k
  have h := ParallelOffsetCompiler.law w p k n V (host g) (by
    intro q u z hz;rw [host,PMF.mem_support_pure_iff] at hz;subst z;apply width) x ()
  refine ⟨h.1,h.2.trans ?_⟩
  have st := Relay.runWith_stateMap (host (g ∘ e)) (EncodedPRFForward.joined (host g) e)
    (fun u => ((),u)) (fun q u => by simp [host,EncodedPRFForward.joined]) (V.machine.runOracle V.time x) ()
  have eq : ((V.runWith (EncodedPRFForward.joined (host g) e) x ((),())).map fun z => (z.1,z.2.2)) =
      V.runWith (host (g ∘ e)) x () := by
    unfold Machine.runWith
    rw [st,PMF.map_comp];exact PMF.map_id _
  exact eq.trans (ParallelRuntimeVector.law _ _ _ _ _ _)

theorem packets (d n j : ℕ) (hd : 0<d) (g : W → W) (xs : List W)
    (len : xs.length≤j) (width : ∀ u∈xs,u.length=d) :
    bytes d n g j xs.flatten = xs.flatMap (fun u => (g u).take n) := by
  induction j generalizing xs with
  | zero => obtain rfl : xs=[] := List.length_eq_zero_iff.mp (by omega);rfl
  | succ j ih =>
    cases xs with
    | nil => simpa [bytes] using ih [] (by simp) (by simp)
    | cons x xs =>
      have hx := width x List.mem_cons_self
      have ne : x++xs.flatten≠[] := by intro h;have := List.append_eq_nil_iff.mp h;rcases this with ⟨rfl,_⟩;simp at hx;omega
      rw [List.flatten_cons,bytes,if_neg ne,←hx,List.take_left,List.drop_left,hx]
      rw [ih xs (by simpa using len) (fun u h => width u (List.mem_cons_of_mem _ h))]
      rfl
theorem canonical {p L : ℕ} [NeZero p] (w n : ℕ) (hw : 0<w) (room : 2*p≤2^w)
    (idx : Fin L ↪ ZMod p) (k : ZMod p) (f : PrefixCBCExpansion.Block w → PrefixCBCExpansion.Block n) (q : ParallelMACGame.Msg p L) :
    let xs := (HashIndexedXor.positions q).toList
    let g := fun y => PRF.funWord (f (PRF.wordFun w y))
    bytes (2*w) n (g ∘ ParallelOffsetCompiler.code w p k.val) L (xs.flatMap (ParallelRuntimeTag.packet w idx)) =
      xs.flatMap (fun z => PRF.funWord (f (ParallelMessageTag.address w idx k z))) := by
  classical
  let xs := (HashIndexedXor.positions q).toList
  let pkt := ParallelRuntimeTag.packet w idx
  let g := fun y => PRF.funWord (f (PRF.wordFun w y))
  change bytes (2*w) n (g ∘ ParallelOffsetCompiler.code w p k.val) L (xs.map pkt).flatten=_
  rw [packets _ _ _ (by omega) _ _ (by simpa [xs] using HashIndexedXor.position_count q) (by
    intro y hy;obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    simp [pkt,ParallelRuntimeTag.packet,ParallelOffsetRelay.word,Lattices.Algo.length_toBits,two_mul])]
  simp [List.flatMap_map,Function.comp_def,pkt,ParallelRuntimeTag.packet,ParallelOffsetCompiler.canonical w hw room idx k,
    g,ParallelMessageTag.address,List.take_of_length_le (PRF.funWord_length _).le,xs]
end Foundations.ParallelInnerRuntime
