import Definitions.Def_Foundations_ThresholdSpanPivotCost
import Definitions.Def_Foundations_ThresholdGSFlatVector

/-! A row-reduction pass takes the packed pivot row and packed matrix.
A fixed public pivot column drives runtime operand routing for every matrix
entry, including the augmented column when it is part of the matrix. -/
namespace Foundations.ThresholdSpanMatrixPass
open SigabaNeo SigabaNeo.Lattices.Algo Cslib CurveField RSAHashWires RSAHashStages ShamirRoot
open ThresholdSpanPivotTape (arg cell)
open PrimeShamirTapeSchemes (pack)
variable {q m n : ℕ} [Fact q.Prime]
def slot (i : Fin m) (j : Fin n) := finProdFinEquiv (i,j)
def point (z : Fin (m*n)) : Fin m × Fin n := finProdFinEquiv.symm z
def packed (w : ℕ) (a : Fin m → Fin n → ZMod q) := pack w (fun z => a (point z).1 (point z).2)
def get (w reg : ℕ) {n : ℕ} (i : Fin n) : Expr := .take w (.drop (i.val*w) (.reg reg))
def job (w : ℕ) (j : Fin n) (z : Fin (m*n)) := tuple [get w 0 j,get w 1 (slot (point z).1 j),
  get w 0 (point z).2,get w 1 z]
def layout (m n w : ℕ) := [w*n,w*(m*n)]
def cap (m n w : ℕ) := (m*n)*(2*bytes [w,w,w,w]+1)
noncomputable def machine (q m : ℕ) {n : ℕ} (j : Fin n) :=
  (route (layout m n (W q)) (tuple (List.ofFn (job (m:=m) (W q) j)))).M.andThenLin
    (ThresholdSpanPivotBatch.batch q (cap m n (W q)) (m*n))
def update (p : Fin n → ZMod q) (a : Fin m → Fin n → ZMod q) (j : Fin n) (z : Fin (m*n)) :=
  a (point z).1 (point z).2-(a (point z).1 j/p j)*p (point z).2

theorem run (p : Fin n → ZMod q) (a : Fin m → Fin n → ZMod q) (j : Fin n) (hp : p j≠0) :
    (machine q m j).run (encodeTuple [pack (W q) p,packed (W q) a])=
      PMF.pure (encodeTuple (List.ofFn (fun z => word q (update p a j z).val))) := by
  let w := W q
  let fs := [pack w p,packed w a]
  let args := fun z : Fin (m*n) => arg (p j) (a (point z).1 j) (p (point z).2) (a (point z).1 (point z).2)
  let xs := List.ofFn args
  have select (z : Fin (m*n)) : eval id (encodeTuple fs) fs (job w j z)=args z := by
    have proj (i : Fin m) (l : Fin n) : point (slot i l)=(i,l) := finProdFinEquiv.symm_apply_apply _
    simp only [fs,job,get,eval_tuple,List.map_cons,List.map_nil,eval,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some,packed,ThresholdGSFlatVector.slice,proj]
    rfl
  have routeLaw := route_run (layout m n w) (tuple (List.ofFn (job (m:=m) w j))) fs (by simp [fs,packed,layout])
  rw [eval_tuple,List.map_ofFn] at routeLaw
  change (route _ _).M.run _=PMF.pure (encodeTuple (List.ofFn (fun z => eval id (encodeTuple fs) fs (job w j z)))) at routeLaw
  simp_rw [select] at routeLaw
  have fits : (encodeTuple xs).length≤cap m n w := by
    apply GenericThresholdDec.tuple_bound _ _ _ (by simp [xs])
    intro t ht
    obtain ⟨z,rfl⟩ := List.mem_ofFn.mp ht
    simp [args,arg,fields,word,AdditivePad.word,enc_len,w]
  have rows (z : Fin (m*n)) : (cell q).M.run (args z)=PMF.pure (word q (update p a j z).val) :=
    ThresholdSpanPivotTape.run _ _ _ _ hp
  have all : xs.map (cell q).M.run=(List.ofFn (fun z => word q (update p a j z).val)).map PMF.pure := by
    simp [xs,List.map_ofFn,Function.comp_def,rows]
  have h := GenericThresholdSig.MapTape.applyAll_run (cell q).M (GGMHM.idM ((m*n)*(2*w+1))) xs _ fits
  rw [show xs.length=m*n from List.length_ofFn,all,GenericThresholdDec.seq_pure,PMF.pure_bind] at h
  rw [machine,Machine.run_andThenLin,routeLaw,PMF.pure_bind]
  apply h.trans
  apply GGMHM.run_idM
  apply GenericThresholdDec.tuple_bound _ _ _ (by simp)
  intro t ht
  obtain ⟨z,rfl⟩ := List.mem_ofFn.mp ht
  simp [word,AdditivePad.word,w]

structure Params where
  q : ℕ
  m : ℕ
  n : ℕ
  j : Fin n
def size (s : Params) := W s.q+s.m+s.n

theorem uniform : ∃ K e : ℕ,∀ s : Params,(machine s.q s.m s.j).cost≤K*(size s+1)^e := by
  change MerkleBounds.Poly size _
  have w : MerkleBounds.Poly size (fun i => W i.q) := MerkleBounds.linear (by intro i;unfold size;omega)
  have m : MerkleBounds.Poly size Params.m := MerkleBounds.linear (by intro i;unfold size;omega)
  have n : MerkleBounds.Poly size Params.n := MerkleBounds.linear (by intro i;unfold size;omega)
  have room : MerkleBounds.Poly size (fun i => cap i.m i.n (W i.q)) := by
    simp only [cap,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul
  have routed (i : Params) : width (bytes (layout i.m i.n (W i.q))) (layout i.m i.n (W i.q))
      (tuple (List.ofFn (job (m:=i.m) (W i.q) i.j)))≤cap i.m i.n (W i.q) := by
    let w := W i.q
    let ks := layout i.m i.n w
    have each (z : Fin (i.m*i.n)) : width (bytes ks) ks (job w i.j z)≤bytes [w,w,w,w] := by
      simp [ks,job,get,tuple,width,bytes,layout];omega
    have all (zs : List (Fin (i.m*i.n))) : width (bytes ks) ks (tuple (zs.map (job w i.j)))≤zs.length*(2*bytes [w,w,w,w]+1) := by
      induction zs with
      | nil => simp [tuple,width]
      | cons z zs ih =>
        change (2*width (bytes ks) ks (job w i.j z)+1)+_≤(zs.length+1)*_
        rw [Nat.add_mul,one_mul,add_comm (zs.length*_)]
        exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (each z)) 1) ih
    simpa [List.ofFn_eq_map,cap,ks,w] using all (List.finRange (i.m*i.n))
  have prep := GQCost.rt (z:=size) (ks:=fun i => layout i.m i.n (W i.q)) (e:=fun i => tuple (List.ofFn (job (m:=i.m) (W i.q) i.j))) (by
    simp only [layout,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul) (room.of_le routed)
  obtain ⟨A,d,h⟩ := ThresholdSpanPivotCost.uniform
  have loop := ((MerkleBounds.const A).mul ((((w.add room).add (m.mul n)).add (MerkleBounds.const 1)).pow d)).of_le (fun i => h i.q (cap i.m i.n (W i.q)) (i.m*i.n))
  exact GenericThresholdSig.KeyGenTape.seqCost (prep.of_le fun _ => Stage.cost _) loop
end Foundations.ThresholdSpanMatrixPass
