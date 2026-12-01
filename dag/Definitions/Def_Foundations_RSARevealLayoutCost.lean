import Definitions.Def_Foundations_RSARevealInverterCost
import Definitions.Def_Foundations_GQCost
/-! # RSA reveal tape layouts are polynomial in public dimensions
Bounds depend on the count of marked slots and their width. They hold for
every mask and do not depend on the bits stored in the rows. -/
namespace Foundations.RSARevealLayoutCost
open SigabaNeo SigabaNeo.Lattices.Algo RSARevealInverterCost RSAHashStages RSAHashWires MerkleBounds
def dim (x : Arg) := x.A.cost+w x+x.rp.e.size+k x+x.T
abbrev Q := Poly dim
theorem widths : Q w ∧ Q k ∧ Q (fun x => x.rp.e.size) ∧ Q Arg.T ∧ Q (fun x => x.A.cost) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply linear <;> intro x <;> unfold dim <;> omega
theorem sizeN : Q N := (widths.2.1.add (const 2)).mul (((const 2).mul widths.1).add (const 1))

theorem tupleSize (N c : ℕ) (ks : List ℕ) (es : List Expr) (h : ∀ e∈es,width N ks e≤c) :
    width N ks (tuple es)≤es.length*(2*c+1) := by
  induction es with
  | nil => simp [width,tuple]
  | cons e es ih =>
    have h1:=h e (.head _);have h2:=ih (fun u hu=>h u (.tail _ hu))
    simp only [tuple,width,List.length_cons,Nat.add_mul];omega

theorem byteSize (ks : List ℕ) (c : ℕ) (h : ∀ n∈ks,n≤c) : bytes ks≤ks.length*(2*c+1) := by
  induction ks with
  | nil => simp [bytes]
  | cons a ks ih =>
    have h1:=h a (.head _);have h2:=ih (fun u hu=>h u (.tail _ hu))
    simp [bytes,Nat.add_mul] at *;omega

theorem reg (ks : List ℕ) (i c : ℕ) (h : ∀ n∈ks,n≤c) : ks[i]?.getD 0≤c := by
  cases e : ks[i]? with
  | none => simp
  | some n => exact h n (List.mem_of_getElem? e)

theorem inputCost : Q (fun x => (inputR x).bound) := by
  apply GQCost.wire
  · have hw:=widths.1;change Q (fun x => 2*(w x+(w x+0))+2)
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  · refine Poly.of_le (g:=fun x => (k x+2)*(2*(4*w x+2)+1)) ?_ ?_
    · have hw:=widths.1;have hk:=widths.2.1;with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
    · intro x;unfold RSARevealSampledDriver.prep
      apply le_trans (tupleSize _ (4*w x+2) _ _ ?_) (by simp [k])
      intro a ha;rcases List.mem_append.mp ha with h|h
      · obtain ⟨m,_,rfl⟩:=List.mem_map.mp h
        cases m <;> simp [RSARevealTableMachine.arg,tuple,width] <;> omega
      · simp at h;rcases h with rfl|rfl <;> simp [width] <;> omega

def preKs (x : Arg) := w x::w x::List.replicate (k x) (w x)
theorem preWidth (x : Arg) : ∀ t∈preKs x,t≤w x := by simp [preKs]
theorem preCost : Q (fun x => (pre x).bound) := by
  change Q (fun x => (route (preKs x) _).bound)
  apply GQCost.wire
  · refine Poly.of_le (g:=fun x => (k x+2)*(2*w x+1)) ?_ (fun x => (byteSize _ _ (preWidth x)).trans (by simp [preKs]))
    have hw:=widths.1;have hk:=widths.2.1;with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  · refine Poly.of_le (g:=fun x => (k x+k x)*(2*(6*w x+3)+1)) ?_ ?_
    · have hw:=widths.1;have hk:=widths.2.1;with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
    · intro x
      unfold RSARevealAccepted.prepare
      apply le_trans (tupleSize _ (6*w x+3) _ _ ?_) (by simp [RSARevealAccepted.flags,k])
      have r:=fun i =>reg _ i _ (preWidth x)
      intro e he;rcases List.mem_append.mp he with h|h
      · obtain ⟨⟨i,m⟩,_,rfl⟩:=List.mem_map.mp h
        cases m <;> simp [tuple,width] <;> have :=r 0 <;> have :=r 1 <;> have :=r (2+i) <;> omega
      · obtain ⟨⟨i,m⟩,_,rfl⟩:=List.mem_map.mp h
        cases m <;> simp [width] <;> have :=r (2+i) <;> omega

def midKs (x : Arg) := RSARevealAccepted.widths (w x) x.ms++List.replicate (k x) (2*w x+1)
theorem midWidth (x : Arg) : ∀ t∈midKs x,t≤2*w x+1 := by
  intro t ht;rcases List.mem_append.mp ht with h|h
  · obtain ⟨m,_,rfl⟩:=List.mem_map.mp h;cases m <;> simp <;> omega
  · obtain ⟨_,rfl⟩:=List.mem_replicate.mp h;omega

theorem midCost : Q (fun x => (mid x).bound) := by
  change Q (fun x => (route (midKs x) _).bound)
  have hw:=widths.1;have hk:=widths.2.1
  apply GQCost.wire
  · refine Poly.of_le (g:=fun x => (k x+k x)*(2*(2*w x+1)+1)) ?_ (fun x => (byteSize _ _ (midWidth x)).trans (by simp [midKs,RSARevealAccepted.widths,k]))
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  · refine Poly.of_le (g:=fun x => (k x+1)*(2*(k x*(2*w x+1)+(2*w x+1))+1)) ?_ ?_
    · with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
    · intro x
      unfold RSARevealAccepted.finishExpr
      apply le_trans (tupleSize _ (k x*(2*w x+1)+(2*w x+1)) _ _ ?_) (by simp [HORSTManyPaths.rows,k])
      intro e h;rcases List.mem_cons.mp h with rfl|h
      · apply le_trans (tupleSize _ (w x) _ _ ?_) (by simp [HORSTManyPaths.rows,k])
        intro e he;obtain ⟨a,_,rfl⟩:=List.mem_map.mp he;rfl
      · obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
        exact (reg _ _ _ (midWidth x)).trans (Nat.le_add_left ..)

theorem duplicated : Q (fun x => (dup x).bound) := by
  apply GQCost.wire sizeN
  exact (((const 2).mul sizeN).add (const 1)).add sizeN

theorem dropped : Q (fun x => (drop x).bound) := by
  apply GQCost.wire (sizeN.add (const 1))
  exact (sizeN.add (const 1)).of_le (fun _ => Nat.sub_le ..)

end Foundations.RSARevealLayoutCost
