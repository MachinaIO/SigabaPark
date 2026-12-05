import Definitions.Def_Foundations_HORSTManyPaths
import Definitions.Def_Foundations_MerkleTreeOracle

/-! # Raw key derivation at every internal node of one Merkle signing path
The encoded path is a tuple of fixed-width branch labels. Each proper nonempty
prefix is routed to the supplied key-derivation machine in root-to-leaf order.
The independently generated root, payload and original path stay on tape.
The same circuit handles a path of length zero or one. -/
namespace Foundations.MerkleInternalKeys
open SigabaNeo Cslib RSAHashWires RSAHashStages
abbrev W := List Bool
def prefixes (p : List W) := (List.range (p.length-1)).map fun j => encodeTuple (p.take (j+1))
def expr (d : ℕ) := tuple
  (((List.range (d-1)).map fun j => tuple (HORSTManyPaths.rows (j+1) 2))++
    [.reg 0,.reg 1]++HORSTManyPaths.rows d 2)
def layout (w d m k : ℕ) := m::k::List.replicate d w
theorem prefix_law (x msg root : W) (p : List W) (j : ℕ) (hj : j≤p.length) :
    (HORSTManyPaths.rows j 2).map (eval id x (msg::root::p))=p.take j := by
  have h:=HORSTManyPaths.eval_rows x [msg,root] (p.take j) (p.drop j)
  simpa [List.append_assoc,List.length_take,min_eq_left hj] using h

theorem route_law (w m k : ℕ) (msg root : W) (p : List W) (hm : msg.length=m) (hk : root.length=k)
    (hw : ∀ i∈p,i.length=w) :
    (route (layout w p.length m k) (expr p.length)).M.run (encodeTuple (msg::root::p))=
      PMF.pure (encodeTuple (prefixes p++msg::root::p)) := by
  rw [route_run _ _ _ (by simp [layout,hm,hk,HORSTManyPaths.field_lengths p w hw])]
  have rows:=HORSTManyPaths.eval_rows (encodeTuple (msg::root::p)) [msg,root] p []
  simp only [List.length_cons,List.length_nil,List.append_nil,List.cons_append,List.nil_append] at rows
  simp only [expr,eval_tuple,List.map_append,List.map_map,Function.comp_def,rows,List.map_cons,List.map_nil,
    eval,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,List.cons_append,List.nil_append,prefixes]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  apply congrArg PMF.pure
  apply congrArg encodeTuple
  apply congrArg (fun z => z++msg::root::p)
  apply List.map_congr_left
  intro j hj;rw [prefix_law _ _ _ _ _ (by have :=List.mem_range.mp hj;omega)]

def cap (w d m k : ℕ) := d*(2*w+1)+m+k+w+1
noncomputable def machine (w d m k : ℕ) (derive finish : Machine) :=
  (route (layout w d m k) (expr d)).M.andThenLin (RevocationTree.Batch.machine derive finish
    (derive.time+cap w d m k) (d-1) (d+2))

theorem execution (w m k : ℕ) (msg root : W) (p : List W) (hm : msg.length=m) (hk : root.length=k)
    (hw : ∀ i∈p,i.length=w) (derive finish : Machine) :
    (machine w p.length m k derive finish).run (encodeTuple (msg::root::p))=
      (RevocationTree.Batch.allCalls derive (prefixes p)).bind fun ks =>
        finish.run (encodeTuple ((msg::root::p)++ks)) := by
  rw [machine,Machine.run_andThenLin,route_law _ _ _ _ _ _ hm hk hw,PMF.pure_bind]
  have len : (prefixes p).length=p.length-1 := by simp [prefixes]
  have h:=RevocationTree.Batch.run_machine derive finish (derive.time+cap w p.length m k)
    (prefixes p) (msg::root::p) (Nat.le_add_right ..)
  simp only [len,List.length_cons] at h
  apply h
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    have l:=Glue.length_encodeTuple_eq (p.take (j+1)) w (fun i hi => hw i (List.mem_of_mem_take hi))
    have le:=Nat.mul_le_mul_right (2*w+1) (List.length_take_le' (j+1) p)
    rw [l];unfold cap;omega
  · rcases List.mem_cons.mp hx with rfl|hx
    · unfold cap;omega
    rcases List.mem_cons.mp hx with rfl|hx
    · unfold cap;omega
    · rw [hw _ hx];unfold cap;omega

theorem fixed (w m k : ℕ) (msg root : W) (p : List W) (hm : msg.length=m) (hk : root.length=k)
    (hw : ∀ i∈p,i.length=w) (derive finish : Machine) (F : List W → W)
    (hF : ∀ j,j<p.length-1 → derive.run (encodeTuple (p.take (j+1)))=PMF.pure (F (p.take (j+1)))) :
    (machine w p.length m k derive finish).run (encodeTuple (msg::root::p))=
      finish.run (encodeTuple ((msg::root::p)++(List.range (p.length-1)).map (fun j => F (p.take (j+1))))) := by
  rw [execution _ _ _ _ _ _ hm hk hw]
  have calls : RevocationTree.Batch.allCalls derive (prefixes p)=PMF.pure
      ((List.range (p.length-1)).map fun j => F (p.take (j+1))) := by
    apply HORSTManyPaths.batch_pure
    apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    exact List.forall₂_same.mpr fun j hj => hF j (List.mem_range.mp hj)
  rw [calls,PMF.pure_bind]
end Foundations.MerkleInternalKeys
