import Definitions.Def_Foundations_ThresholdBLSGroupedSource
import Definitions.Def_Foundations_GQCost

/-! Group a flat tuple of fixed-width row replies by public owner counts. -/
namespace Foundations.ThresholdBLSGroupTape
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib RSAHashWires RSAHashStages ShamirRoot MerkleBounds
abbrev W := List Bool

def cuts (w : ℕ) : List ℕ → ℕ → List Expr
  | [],_ => []
  | n::ns,k => .take (n*(2*w+1)) (.drop k (.reg 0)) :: cuts w ns (k+n*(2*w+1))

def total (w : ℕ) (ns : List ℕ) := ns.sum*(2*w+1)
noncomputable def machine (w : ℕ) (ns : List ℕ) := route [total w ns] (tuple (cuts w ns 0))

theorem block_len (w : ℕ) (xs : List W) (hw : ∀ x∈xs,x.length=w) :
    (encodeTuple xs).length=xs.length*(2*w+1) := by
  induction xs with
  | nil => simp [encodeTuple_nil]
  | cons x xs ih =>
    rw [encodeTuple_cons,List.length_append,MultiTapeTM.length_frame,hw _ (.head _),
      ih (fun y hy => hw y (.tail _ hy)),List.length_cons,Nat.add_mul,one_mul]
    omega

theorem cut_law (w : ℕ) (xs : List (List W)) (hw : ∀ b∈xs,∀ x∈b,x.length=w)
    (pre : W) :
    let raw := pre ++ (xs.map encodeTuple).flatten
    (cuts w (xs.map List.length) pre.length).map (eval id (encodeTuple [raw]) [raw])=xs.map encodeTuple := by
  induction xs generalizing pre with
  | nil => rfl
  | cons b bs ih =>
    have len := block_len w b (hw _ (.head _))
    have h := ih (fun y hy => hw y (.tail _ hy)) (pre++encodeTuple b)
    simp only [List.map_cons,List.flatten_cons,List.length_append,len] at h ⊢
    simp only [cuts,List.map_cons,eval,List.getElem?_cons_zero,Option.getD_some,List.drop_left]
    rw [←len,List.take_left]
    simpa only [List.append_assoc,List.length_append,len] using congrArg (List.cons (encodeTuple b)) h

theorem flat_len (w : ℕ) (xs : List (List W)) (hw : ∀ b∈xs,∀ x∈b,x.length=w) :
    ((xs.map encodeTuple).flatten).length=total w (xs.map List.length) := by
  induction xs with
  | nil => simp [total]
  | cons b bs ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,block_len w b (hw _ (.head _)),
      ih (fun y hy => hw y (.tail _ hy)),total,List.sum_cons,Nat.add_mul]

theorem run (w : ℕ) (xs : List (List W)) (hw : ∀ b∈xs,∀ x∈b,x.length=w) :
    (machine w (xs.map List.length)).M.run (encodeTuple [(xs.map encodeTuple).flatten])=
      PMF.pure (encodeTuple (xs.map encodeTuple)) := by
  rw [machine,route_run _ _ _ (by simp [flat_len w xs hw]),eval_tuple]
  simpa using congrArg (fun l => PMF.pure (encodeTuple l)) (cut_law w xs hw [])

theorem grouped {N : ℕ} (counts : Fin N → ℕ) (w : ℕ)
    (ss : ThresholdBLSSelection.Row counts → W) (hw : ∀ i,(ss i).length=w) :
    let blocks := List.ofFn (fun i : Fin N => List.ofFn (fun j : Fin (counts i) => ss ⟨i,j⟩))
    (machine w (List.ofFn counts)).M.run (encodeTuple [(blocks.map encodeTuple).flatten])=
      PMF.pure (ThresholdBLSSelection.grouped counts ss) := by
  let blocks := List.ofFn (fun i : Fin N => List.ofFn (fun j : Fin (counts i) => ss ⟨i,j⟩))
  have h : ∀ b∈blocks,∀ x∈b,x.length=w := by
    intro b hb x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact hw _
  simpa [blocks,ThresholdBLSSelection.grouped,List.map_ofFn,Function.comp_def] using run w blocks h

theorem cuts_bound (w : ℕ) (ns : List ℕ) (k : ℕ) (ks : List ℕ) :
    width (bytes ks) ks (tuple (cuts w ns k))≤2*total w ns+ns.length := by
  induction ns generalizing k with
  | nil => simp [cuts,tuple,width,total]
  | cons n ns ih =>
    have h := ih (k+n*(2*w+1))
    have hl := Nat.min_le_left (n*(2*w+1)) (ks[0]?.getD 0-k)
    simp [cuts,tuple,width,total,Nat.add_mul,Nat.mul_add] at h hl ⊢
    omega

theorem uniform : ∃ C e : ℕ,∀ (w : ℕ) (ns : List ℕ),
    (machine w ns).M.cost ≤ C*(w+ns.sum+ns.length+1)^e := by
  let z := fun i : ℕ × List ℕ => i.1+i.2.sum+i.2.length
  have hw : Poly z (fun i => i.1) := linear (by intro i;unfold z;omega)
  have hs : Poly z (fun i => i.2.sum) := linear (by intro i;unfold z;omega)
  have hn : Poly z (fun i => i.2.length) := linear (by intro i;unfold z;omega)
  have ht := hs.mul (((MerkleBounds.const 2).mul hw).add (MerkleBounds.const 1))
  have b := GQCost.rt (fun i : ℕ × List ℕ => [total i.1 i.2]) (fun i => tuple (cuts i.1 i.2 0))
    (by simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,Nat.add_zero]
        exact ((MerkleBounds.const 2).mul ht).add (MerkleBounds.const 1))
    ((((MerkleBounds.const 2).mul ht).add hn).of_le (fun i => cuts_bound ..))
  obtain ⟨C,e,h⟩ := b.of_le (fun _ => Stage.cost _)
  exact ⟨C,e,fun w ns => h (w,ns)⟩

end Foundations.ThresholdBLSGroupTape
