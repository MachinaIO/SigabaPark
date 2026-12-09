import Definitions.Def_Foundations_ThresholdBLSPackedKernel
import Definitions.Def_Foundations_CurveField

/-! Connect the grouped runtime preprocessor to the packed, row-major solver ABI. -/
namespace Foundations.ThresholdBLSKernelLayout
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes
open ThresholdBLSGroupedKernel ThresholdBLSPackedKernel ThresholdSpanTape ThresholdBLSSelection
open RSAHashStages RSAHashWires ShamirRoot
variable {m n d q : ℕ}

def augmented (r : Equation q d) : Fin (d+1) → ZMod q := Fin.lastCases r.2 r.1
def dense (w : ℕ) (rs : Fin m → Equation q d) :=
  pack w (fun k : Fin (m*(d+1)) => let z := finProdFinEquiv.symm k; augmented (rs z.1) z.2)

theorem row_word (w : ℕ) (r : Equation q d) : pack w (augmented r)=word w r := by
  unfold pack
  rw [List.ofFn_succ']
  simp [word,augmented,pack]

theorem matrix_word (w : ℕ) (rs : Fin m → Equation q d) :
    dense w rs=((List.ofFn rs).map (word w)).flatten := by
  let atCell := fun (k : Fin (m*(d+1))) =>
    let z := finProdFinEquiv.symm k
    toBits w (augmented (rs z.1) z.2).val
  have slots (i : Fin m) (j : Fin (d+1)) (h : i.val*(d+1)+j.val<m*(d+1)) :
      atCell ⟨i.val*(d+1)+j.val,h⟩=toBits w (augmented (rs i) j).val := by
    have he : (⟨i.val*(d+1)+j.val,h⟩ : Fin (m*(d+1)))=finProdFinEquiv (i,j) :=
      Fin.ext (by change _=j.val+(d+1)*i.val;ac_rfl)
    simp only [he,atCell,Equiv.symm_apply_apply]
  change (List.ofFn atCell).flatten=_
  rw [List.ofFn_mul]
  simp only [slots,List.flatten_flatten,List.map_ofFn,Function.comp_def]
  exact congrArg List.flatten (congrArg List.ofFn (funext fun i => row_word w (rs i)))

variable [Fact q.Prime] (counts : Fin n → ℕ) (M : Row counts → Linear q d)
def length (w : ℕ) := w*((ThresholdBLSGroupReply.order counts).length*(d+1))
noncomputable def prepare (w : ℕ) := (ThresholdBLSPackedKernel.machine counts M w).andThenLin
  (routeN (length counts (d:=d) w) [] (.framed .input)).M

theorem packed (J : Finset (Fin n)) (w : ℕ) :
    let rs := rows counts M J
    (prepare counts M w).run (List.ofFn fun i => decide (i∈J)) =
      PMF.pure (encodeTuple [dense w rs.get]) := by
  intro rs
  have hl : rs.length=(ThresholdBLSGroupReply.order counts).length := by simp [rs,rows]
  have hd : (dense w rs.get).length=length counts (d:=d) w := by simp [dense,length,hl]
  rw [prepare,Machine.run_andThenLin,ThresholdBLSPackedKernel.prepare,PMF.pure_bind]
  have eq := matrix_word w rs.get
  rw [List.ofFn_get] at eq
  rw [←eq,routeN,routing _ _ _ _ hd]
  simp [eval,frame_id,encodeTuple_cons,encodeTuple_nil]

noncomputable def atRow (J : Finset (Fin n)) (i : Fin (ThresholdBLSGroupReply.order counts).length) :=
  let j := ThresholdBLSGroupReply.row counts i
  if j.1∈J then equation (M j) else zeroEq

theorem list_rows (J : Finset (Fin n)) :
    List.ofFn (atRow counts M J)=rows counts M J := by
  apply List.ext_getElem <;> simp [atRow,rows,ThresholdBLSGroupReply.row]
  intros
  rfl

theorem launch (J : Finset (Fin n)) (w : ℕ) :
    (prepare counts M w).run (List.ofFn fun i => decide (i∈J)) =
      PMF.pure (encodeTuple [dense w (atRow counts M J)]) := by
  simpa only [matrix_word,List.ofFn_get,list_rows] using packed counts M J w

theorem installed (w : ℕ) (solver : Machine) (decode : List Bool → Option (Fin d → ZMod q))
    (law : ∀ rs : Fin (ThresholdBLSGroupReply.order counts).length → Equation q d,
      (solver.run (encodeTuple [dense w rs])).map decode =
        PMF.pure (ThresholdSpanEliminate.solve (List.ofFn rs)))
    (J : Finset (Fin n)) (denied : ¬ThresholdSpanSharing.accepts M (ThresholdBLSSpan.rows Sigma.fst J)) :
    ∃ u,(((prepare counts M w).andThenLin solver).run (List.ofFn fun i => decide (i∈J))).map decode =
      PMF.pure (some u) ∧ ∀ i : Row counts,i.1∈J → M i (1,u)=0 := by
  obtain ⟨u,hu,hz⟩ := ThresholdBLSPackedKernel.kernel counts M J denied
  refine ⟨u,?_,hz⟩
  rw [Machine.run_andThenLin,launch,PMF.pure_bind,law,list_rows,hu]

end Foundations.ThresholdBLSKernelLayout
