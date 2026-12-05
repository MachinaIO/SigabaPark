import Definitions.Def_Foundations_GrayAlignedMode
import Definitions.Def_Foundations_CMACMultiblockWire

/-! Raw-bit PMAC and the aligned-message game agree for every prefix length up to L. -/
namespace Foundations.GrayAlignedWire
open SigabaNeo Cslib PrefixCBCExpansion GrayParallelMAC GrayChecksumGame HashIndexedXor
def occupied {n L m : ℕ} (b : Fin m → Block n) (i : Fin L) : Option (Block n) :=
  if h : i.val < m then some (b ⟨i.val,h⟩) else none
def entry {n L m : ℕ} (hm : m≤L) (b : Fin m → Block n) : Fin m ↪ Idx n L where
  toFun i := (Fin.castLE hm i,b i)
  inj' := by intro x y h;exact Fin.ext (congrArg (fun z : Idx n L => z.1.val) h)
theorem entry_apply {n L m : ℕ} (hm : m≤L) (b : Fin m → Block n) (i : Fin m) :
    entry hm b i=(Fin.castLE hm i,b i) := rfl
theorem cells {n L m : ℕ} (hm : m≤L) (b : Fin m → Block n) :
    positions (occupied (L:=L) b)=Finset.univ.map (entry hm b) := by
  apply Finset.ext
  intro z
  constructor
  · intro h
    have got := (Finset.mem_filter.mp h).2
    unfold occupied at got
    split at got
    · rename_i lo
      exact Finset.mem_map.mpr ⟨⟨z.1.val,lo⟩,Finset.mem_univ _,Prod.ext rfl (Option.some.inj got)⟩
    · contradiction
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simp [entry_apply,occupied,i.isLt]
theorem blocks {n : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (s : Block n) (start m : ℕ)
    (b : Fin m → Block n) :
    maskedBlocks e s start (List.ofFn b) = List.ofFn (fun i => b i + scale e (e (gray n (start+i.val))) s) := by
  induction m generalizing start with
  | zero => simp [maskedBlocks]
  | succ m ih =>
    rw [List.ofFn_succ,List.ofFn_succ,maskedBlocks,ih]
    simp [Nat.add_right_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem wire {n L m : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K) (hn : 0<n)
    (hm : m≤L) (b : Fin m → Block n) (z : Block n) (g : Block n → Block n) :
    GrayParallelMAC.tag e X hn g (((List.ofFn b).map PRF.funWord).flatten++PRF.funWord z)=
      GrayAlignedMode.aligned e X g (occupied (L:=L) b,z) := by
  unfold GrayParallelMAC.tag
  rw [CMACMultiblockWire.parts hn (List.ofFn b) z]
  simp only [ending,StandardMACPadding.classes,ite_true,
    blocks,List.map_ofFn,List.sum_ofFn,GrayAlignedMode.aligned,digest,sumHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    cells hm b,Finset.sum_map,Function.comp_def]
  simp [entry_apply,Nat.add_comm,add_assoc,add_comm,add_left_comm]
end Foundations.GrayAlignedWire
