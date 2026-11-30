import Definitions.Def_Foundations_ThresholdRuntimeMatrixCost

/-! Complete row-major matrix, including the all-one secret column.
A common zero child above the original root gives this column an ordinary
address. The tape machine depends only on the depth, dimensions, field and
word width. All gates and leaves are identified by their input addresses. -/
namespace Foundations.ThresholdFormulaDense
open SigabaNeo SigabaNeo.Tape Prog Cslib Turing GlueP GGMHM SigabaNeo.Lattices.Algo
open ThresholdFormulaSharing (Formula Leaf)
open ThresholdFormulaMatrix ThresholdFormulaPath ThresholdRuntimePath ThresholdRuntimeScan
open ThresholdRuntimeMatrix ThresholdRuntimeMatrixCost
variable {I : Type} {d q : ℕ} [Fact q.Prime]

def size {d : ℕ} (f : Formula I d) := Fintype.card (Leaf f)

theorem arity (f : Formula I (d+1)) : f.1≤size f := by
  rw [size,ThresholdFormulaSharing.leaf_card_gate]
  have hh : (∑ i : Fin f.1, 1) ≤ ∑ i, Fintype.card (Leaf (f.2.2 i)) :=
    Finset.sum_le_sum (fun i _ => ThresholdFormulaSharing.leaf_pos (f.2.2 i))
  simpa using hh

theorem sub (f : Formula I (d+1)) (i : Fin f.1) : size (f.2.2 i)≤size f := by
  change Fintype.card (Leaf (f.2.2 i)) ≤ Fintype.card (Leaf f)
  rw [ThresholdFormulaSharing.leaf_card_gate f]
  exact Finset.single_le_sum (f := fun j => Fintype.card (Leaf (f.2.2 j))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem leaf_bound : {d : ℕ} → (f : Formula I d) → (j : Leaf f) → ∀ i∈leaf f j,i<size f
  | 0,_,_,_,h => by cases h
  | _+1,f,⟨a,j⟩,i,h => by
    rcases List.mem_cons.mp h with rfl|hi
    · exact a.isLt.trans_le (arity f)
    · exact (leaf_bound (f.2.2 a) j i hi).trans_le (sub f a)

theorem column_bound : {d : ℕ} → (f : Formula I d) → (z : Col f) →
    (∀ i∈(column f z).1,i<size f) ∧ 0<(column f z).2 ∧ (column f z).2≤size f
  | 0,_,z => Empty.elim z
  | _+1,f,.inl z => by
    simp only [column,List.not_mem_nil,false_implies,implies_true,true_and]
    have ha := arity f;have hg := f.2.1.isLt;have hz := z.isLt;omega
  | _+1,f,.inr ⟨i,z⟩ => by
    obtain ⟨h,l,u⟩ := column_bound (f.2.2 i) z
    refine ⟨?_,l,u.trans (sub f i)⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hh
    · exact i.isLt.trans_le (arity f)
    · exact (h j hh).trans_le (sub f i)

def address {f : Formula I d} (p : Leaf f × Option (Col f)) : Request :=
  ⟨0::leaf f p.1,p.2.elim [] (fun z => 0::(column f z).1),p.2.elim 1 (fun z => (column f z).2)⟩

def coeff {f : Formula I d} (p : Leaf f × Option (Col f)) : ZMod q := p.2.elim 1 (entry f p.1)
def cap (d m : ℕ) := (d+1)*(2*m+1)
def limit (d m n : ℕ) := n*(5*cap d m+2)

theorem path_len (p : List ℕ) (m : ℕ) (h : ∀ i∈p,i≤m) : (path p).length≤p.length*(2*m+1) := by
  simpa [path] using MerkleTree.MTL.length_encodeTuple_le m (p.map digit) (by
    intro a ha;obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha;simpa [digit] using h i hi)

theorem sized {f : Formula I d} (p : Leaf f × Option (Col f)) :
    valid (d+1) (size f) (size f) (cap d (size f)) (address p) ∧
    (serial (address p)).length≤5*cap d (size f)+2 := by
  have pos : 0<size f := ThresholdFormulaSharing.leaf_pos f
  have xs : ∀ i∈(address p).xs,i<size f := by
    intro i hi;rcases List.mem_cons.mp hi with rfl|h; exact pos;exact leaf_bound f p.1 i h
  have len : (address p).xs.length=d+1 := by simp [address,length_leaf]
  have c : 2*size f+1≤cap d (size f) := Nat.le_mul_of_pos_left _ (by omega)
  have gx : (path (address p).xs).length≤cap d (size f) :=
    (path_len _ _ (fun i hi => (xs i hi).le)).trans (by rw [len];rfl)
  have hh : (∀ i∈(address p).ys,i≤size f) ∧ (address p).ys.length≤d+1 ∧
      0<(address p).e ∧ (address p).e≤size f := by
    rcases p with ⟨j,_|z⟩
    · simp [address,pos,Nat.succ_le_iff]
    · obtain ⟨hz,he,hm⟩ := column_bound f z
      exact ⟨fun i hi => by rcases List.mem_cons.mp hi with rfl|h;exact Nat.zero_le _;exact (hz i h).le,
        Nat.succ_le_succ (depth_column f z).le,he,hm⟩
  obtain ⟨hy,hl,hpos,hem⟩ := hh
  have gy := (path_len _ _ hy).trans (Nat.mul_le_mul_right _ hl)
  have ge : (MultiTapeTM.frame (digit (address p).e)).length≤cap d (size f) := by simp [digit,MultiTapeTM.length_frame];omega
  have he : (address p).e∈(List.range (size f)).map (·+1) :=
    List.mem_map.mpr ⟨(address p).e-1,List.mem_range.mpr (by omega),by omega⟩
  exact ⟨⟨len,xs,he,gy,ge⟩,by
    simp only [serial,List.length_append,MultiTapeTM.length_frame] at *
    change (path (address p).ys).length≤cap d (size f) at gy;omega⟩

theorem bounds {f : Formula I d} (ps : List (Leaf f × Option (Col f))) :
    ((ps.map address).flatMap serial).length≤limit d (size f) ps.length := by
  induction ps with
  | nil => simp [limit]
  | cons p ps ih =>
    have hh := (sized p).2
    simp only [List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,limit,Nat.succ_mul ps.length] at *
    omega

theorem cell {f : Formula I d} (w : ℕ) (p : Leaf f × Option (Col f)) :
    result q w (address p)=toBits w (coeff (q := q) p).val := by
  rcases p with ⟨j,_|z⟩
  · simp [result,address,coeff,ThresholdFormulaPath.read]
  · simp [result,address,coeff,ThresholdFormulaPath.read,ThresholdFormulaPath.law]

def dense {f : Formula I d} {m k : ℕ} (js : Fin m ≃ Leaf f) (zs : Fin k ≃ Col f) :=
  (List.ofFn js).flatMap (fun j => (none::(List.ofFn zs).map some).map (fun z => (j,z)))

theorem dense_length {f : Formula I d} {m k : ℕ} (js : Fin m ≃ Leaf f) (zs : Fin k ≃ Col f) :
    (dense js zs).length=m*(k+1) := by simp [dense,List.length_flatMap,Function.comp_def,Nat.mul_comm]

noncomputable def compiler (w q d m n : ℕ) := ThresholdRuntimeMatrixCost.machine w q (d+1) m m (cap d m) n (limit d m n)

theorem image {f : Formula I d} (w : ℕ) (ps : List (Leaf f × Option (Col f))) :
    (compiler w q d (size f) ps.length).run ((ps.map address).flatMap serial) =
      PMF.pure (ps.flatMap (fun p => toBits w (coeff (q := q) p).val)) := by
  let m := size f
  let rs := ps.map address
  have hr : ∀ r∈rs,valid (d+1) m m (cap d m) r := by
    intro r hr;obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr;exact (sized p).1
  have hn := bounds ps
  have st (x : List Bool) : inputStore (0:Fin 42) x=store x [] [] [] [] [] := by
    funext j;fin_cases j <;> simp [inputStore,store]
  rw [compiler,ThresholdRuntimeMatrixCost.machine,run_boundedM _ (resource ..).1 (resource ..).2.1,
    List.take_of_length_le (by omega : ((ps.map address).flatMap serial).length≤limit d (size f) ps.length+1),st]
  have h := law_code (q := q) w (d+1) m m (cap d m) rs hr [] [] [] [] []
  simpa [rs,m,List.flatMap_map,Function.comp_def,cell] using congrArg PMF.pure h

theorem compile_full {f : Formula I d} {m k : ℕ} (w : ℕ) (js : Fin m ≃ Leaf f) (zs : Fin k ≃ Col f) :
    let ps := dense js zs
    let M := compiler w q d m (m*(k+1))
    M.run ((ps.map address).flatMap serial) = PMF.pure (ps.flatMap (fun p => toBits w (coeff (q := q) p).val)) ∧
    M.cost ≤ (KM+6*3^42*65*241)*(limit d m (m*(k+1))+
      (m*(k+1))*cellBudget w (d+1) m m (cap d m)+3)^2 := by
  dsimp only
  have hm : size f=m := (Fintype.card_congr js).symm.trans (Fintype.card_fin m)
  exact ⟨by simpa only [hm,dense_length] using image (q := q) w (dense js zs),ThresholdRuntimeMatrixCost.cost ..⟩

end Foundations.ThresholdFormulaDense
