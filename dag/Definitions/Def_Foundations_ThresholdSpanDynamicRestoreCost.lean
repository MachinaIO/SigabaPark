import Definitions.Def_Foundations_ThresholdSpanDynamicRestore
namespace Foundations.ThresholdSpanDynamicRestoreCost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib CurveField MerkleBounds GQCost ShamirRoot
open ThresholdSpanDynamicRestore Yao.PrepWriter Cascade.PacketRoute
open ThresholdSpanDynamicPass (datum)
def col (w n : ℕ) := (n+1)*w+6*w+6
theorem datum_bound (w n : ℕ) {s : ℕ} (j : Fin s) (h : s≤n+1) (r : Fin 40) :
    (datum w r j).bound≤col w n := by
  have := Nat.mul_le_mul_right w (j.isLt.le.trans h)
  simp [datum,slice,col];omega
theorem join_bound (xs : List Writer) (B : ℕ) (h : ∀ x∈xs,x.bound≤B) :
    (join xs).bound ≤ xs.length*B+1 := by
  induction xs with
  | nil => simp [join,lit]
  | cons a xs ih =>
    have ha := h a (by simp)
    have hh := ih (fun a ha => h a (by simp [ha]))
    simp only [join,cat,List.length_cons,Nat.succ_mul];omega
theorem flag_bound (k off : ℕ) : (keepFlag k off).bound≤12+k*(off+k+7) := by
  induction k generalizing off with
  | zero => simp [keepFlag,field,slice]
  | succ k ih =>
    have h := ih (off+1)
    simp only [keepFlag,test,lit,List.length_cons,List.length_nil]
    rw [show off+1+k+7=off+(k+1)+7 by omega] at h
    rw [Nat.succ_mul];omega
def packet (w n : ℕ) := 200*(n*col w n+w*n+w+w*(w+7)+10)
theorem pre_bound (q n : ℕ) (j : Option (Fin n)) : (pre q j).bound ≤ packet (W q) n := by
  let w := W q
  have mask : (join (List.ofFn fun i : Fin n => if j=some i then lit (word q 0) else datum w 1 i)).bound≤n*col w n+1 := by
    apply (join_bound _ (col w n) ?_).trans_eq (by simp)
    intro x hx;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    split
    · simp only [Option.elim_none,lit,word,AdditivePad.word,length_toBits,col,w,W];omega
    · exact datum_bound _ _ _ (by omega) _
  have v : (j.elim (lit (word q 1)) (datum w 1)).bound≤col w n := by
    cases j with
    | none => simp only [Option.elim_none,lit,word,AdditivePad.word,length_toBits,col,w,W];omega
    | some i => exact datum_bound _ _ _ (by omega) _
  have x : (j.elim (lit (word q 0)) (datum w 2)).bound≤col w n := by
    cases j with
    | none => simp only [Option.elim_none,lit,word,AdditivePad.word,length_toBits,col,w,W];omega
    | some i => exact datum_bound _ _ _ (by omega) _
  change (pre q j).bound≤_
  simp only [pre,tuple,cat,framed,field,slice,lit,List.length_nil]
  simp only [w,lit] at mask v x
  unfold packet col at *
  have eq : W q*n=n*W q := Nat.mul_comm ..
  rw [eq] at *
  simp only [Nat.add_mul,one_mul] at *
  omega
theorem post_bound (q n : ℕ) (j : Option (Fin n)) : (post q j).bound ≤ packet (W q) n := by
  let w := W q
  have flag : (j.elim (keepFlag w 0) (fun _ => field 1 4)).bound≤12+w*(w+7) := by
    cases j with
    | none => simpa using flag_bound w 0
    | some i => simp [field,slice];omega
  have mask : (join (List.ofFn fun i : Fin n => datum w 2 (if j=some i then (0 : Fin (n+1)) else i.succ))).bound≤n*col w n+1 := by
    apply (join_bound _ (col w n) ?_).trans_eq (by simp)
    intro x hx;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact datum_bound _ _ _ (by omega) _
  simp only [post,tuple,cat,framed,lit,List.length_nil]
  dsimp only [w] at flag mask
  unfold packet
  omega
theorem selector_bound (w n : ℕ) (f : Option (Fin n) → Writer) (B : ℕ) (hf : ∀ j,(f j).bound≤B) :
    (selector w f).bound≤B+n*w*(n*w+B+5) := by
  apply (ThresholdSpanPivotWriter.choose_bound w B _ _ (fun j => hf (some j)) _).trans
  simp only [List.length_finRange];exact Nat.add_le_add_right (hf _) _
structure Inputs where
  q : ℕ
  n : ℕ
  [prime : Fact q.Prime]
attribute [instance] Inputs.prime
def size (s : Inputs) := W s.q+s.n
theorem uniform : ∃ K e : ℕ, ∀ i : Inputs,(machine i.q i.n).bound≤K*(size i+1)^e := by
  change Poly size _
  have w : Poly size (fun i => W i.q) := linear (by intro i;unfold size;omega)
  have n : Poly size Inputs.n := linear (by intro i;unfold size;omega)
  have B : Poly size (fun i => packet (W i.q) i.n) := by
    unfold packet col
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have sel := B.add ((n.mul w).mul (((n.mul w).add B).add (MerkleBounds.const 5)))
  have preB := sel.of_le (fun i => selector_bound (W i.q) i.n _ _ (pre_bound i.q i.n))
  have postB := sel.of_le (fun i => selector_bound (W i.q) i.n _ _ (post_bound i.q i.n))
  have inputB : Poly size (fun i => (route (RSAHashStages.bytes [W i.q*i.n,W i.q*i.n,W i.q,1]) [1,2,3,4] (selector (W i.q) (pre i.q (n:=i.n)))).bound) := by
    simp only [route,RSAHashStages.bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have rest : Poly size (fun i => (ThresholdSpanRestoreTape.machine i.q (0 : Fin (i.n+1))).bound) := by
    obtain ⟨c,k,h⟩ := ThresholdSpanRestoreCost.uniform
    exact ((MerkleBounds.const c).mul (((w.add (n.add (MerkleBounds.const 1))).add (MerkleBounds.const 1)).pow k)).of_le
      (fun i => h ⟨i.q,i.n+1,0⟩)
  unfold machine Cascade.PacketChain.carry Cascade.PacketChain.chain
  apply sqStage inputB (sqStage ?_ ?_)
  · exact GQExtractCost.carry inputB rest
  · have firstB := GQExtractCost.carry inputB rest
    change Poly size (fun i => GGMHM.KM*(_+4*(8*(_+1)+2)+2*(selector (W i.q) (post i.q (n:=i.n))).bound+2)^2)
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
end Foundations.ThresholdSpanDynamicRestoreCost
