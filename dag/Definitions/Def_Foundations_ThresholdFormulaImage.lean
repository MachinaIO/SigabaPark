import Definitions.Def_Foundations_ThresholdFormulaImageTape
import Definitions.Def_Foundations_MerkleTree_LoopSize

/-! Formula images for arbitrary ordered row/column requests, including the
row-major image of the full matrix. The emitted words are field coefficients.
The constant secret column is implicit in the prime-field dealer. -/
namespace Foundations.ThresholdFormulaImage
open SigabaNeo SigabaNeo.Tape Prog Cslib Turing GlueP GGMHM ElGamalM SigabaNeo.Lattices.Algo
open ThresholdFormulaLookup ThresholdFormulaPath ThresholdFormulaImageTape ThresholdFormulaMatrix ThresholdFormulaSharing
variable {I : Type} {d q : ℕ} [Fact q.Prime] {f : Formula I d}

def gates (pairs : List (Leaf f × Col f)) := pairs.map (fun p => token (column f p.2).1 (column f p.2).2)
def rows (q w E : ℕ) (js : List (Leaf f)) := js.map (fun j => table w q E [] (leaf f j))
def imageWords (w : ℕ) (pairs : List (Leaf f × Col f)) :=
  pairs.flatMap (fun p => toBits w (entry (q := q) f p.1 p.2).val)

theorem result (w E : ℕ) (pairs : List (Leaf f × Col f))
    (he : ∀ p∈pairs,(column f p.2).2 ∈ (List.range E).map (·+1)) :
    values w (rows q w E (pairs.map Prod.fst)) (gates pairs)=imageWords (q := q) w pairs := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    have h := hit (q := q) w E (column f p.2).2 (he p (by simp)) (leaf f p.1) (column f p.2).1 []
    simp only [List.nil_append,ThresholdFormulaPath.law] at h
    simpa only [rows,gates,List.map_cons,values,imageWords,List.flatMap_cons,h,List.take_of_length_le
      (show (toBits w (entry (q := q) f p.1 p.2).val).length≤w by simp)] using
      congrArg (toBits w (entry (q := q) f p.1 p.2).val ++ ·) (ih (fun j hj => he j (by simp [hj])))

theorem law (w E K N : ℕ) (pairs : List (Leaf f × Col f))
    (he : ∀ p∈pairs,(column f p.2).2 ∈ (List.range E).map (·+1))
    (hk : ∀ k∈gates pairs,k.length≤K) (hn : (encodeTuple (gates pairs)).length≤N) :
    (machine w K N (rows q w E (pairs.map Prod.fst))).run (encodeTuple (gates pairs))=
      PMF.pure (imageWords (q := q) w pairs) := by
  rw [image _ _ _ _ _ (by simp [rows,gates]) hk hn,result _ _ _ he]

theorem table_size (w q E : ℕ) (p xs : List ℕ) : (table w q E p xs).length=xs.length*E := by
  induction xs generalizing p with
  | nil => simp [table]
  | cons i xs ih => simp [table,ih,Nat.succ_mul,Nat.add_comm]

theorem rows_count (w E : ℕ) (js : List (Leaf f)) (t : Table) (ht : t∈rows q w E js) :
    t.length=d*E := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  rw [table_size,length_leaf]

theorem key_size (w q E D A : ℕ) (xs p : List ℕ) (hlen : p.length+xs.length≤D)
    (hb : ∀ i∈p++xs,i≤A) (v : Word × Word) (hv : v∈table w q E p xs) :
    v.1.length+v.2.length≤(D+1)*(2*(A+E)+1)+w := by
  induction xs generalizing p with
  | nil => simp [table] at hv
  | cons i xs ih =>
    rw [table,List.mem_append] at hv
    rcases hv with ht | ht
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
      have he := List.mem_range.mp hj
      have hk := MerkleTree.MTL.length_encodeTuple_le (A+E)
        (((j+1)::p).map (fun n => List.replicate n true)) (by
          intro a ha
          obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ha
          simp only [List.length_replicate]
          rcases List.mem_cons.mp hn with rfl|hn
          · omega
          · have := hb n (List.mem_append_left _ hn); omega)
      simp only [List.length_map,List.length_cons] at hk
      have hp : p.length+1≤D+1 := by simp at hlen;omega
      have h' := hk.trans (Nat.mul_le_mul_right _ hp)
      simpa [token,powerWord] using Nat.add_le_add_right h' w
    · apply ih (p++[i]) (by simp at *;omega) (by simpa [List.append_assoc] using hb) ht

theorem cost (w E K N A : ℕ) (js : List (Leaf f))
    (ha : ∀ j∈js,∀ i∈leaf f j,i≤A) :
    (machine w K N (rows q w E js)).cost ≤ (KM+6*3^42*65*241)*
      (N+js.length*(8*K+3*w+(d*E)*((d+1)*(2*(A+E)+1)+w+10)+16)+3)^2 := by
  have h := budget w K N ((d+1)*(2*(A+E)+1)+w) (d*E) (rows q w E js) (by
    intro t ht
    refine ⟨(rows_count w E js t ht).le,?_⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    exact fun v hv => key_size w q E d A (leaf f j) [] (by simp [length_leaf]) (by simpa using ha j hj) v hv)
  simpa [rows] using h

end Foundations.ThresholdFormulaImage
