import Definitions.Def_Foundations_ThresholdSpanSharedChoice

/-! Each row selects a reduced argument before calling the solver for the
shortened system. The original matrix is retained for reverse substitution. -/
namespace Foundations.ThresholdSpanSharedSolver
open SigabaNeo Cslib CurveField ShamirRoot ThresholdSpanPackedRows ThresholdSpanSolverStep ThresholdSpanEliminate
open RSAHashStages RSAHashWires
open PrimeShamirTapeSchemes (pack)
variable {q m n : ℕ} [Fact q.Prime]
def postSizes (q m n : ℕ) := [W q*cells (m+1) n,1,W q*n]
noncomputable def scan (sel : Fin n → Stage → Stage → Stage) (yes : Fin n → Stage) (base : Stage) : List (Fin n) → Stage
  | [] => base
  | j::js => sel j (yes j) (scan sel yes base js)
theorem scan_run (sel : Fin n → Stage → Stage → Stage) (p : Fin n → Bool) (w : List Bool)
    (selects : ∀ j a b,(sel j a b).M.run w=(if p j then a else b).M.run w)
    (yes : Fin n → Stage) (base : Stage) (js : List (Fin n)) :
    (scan sel yes base js).M.run w=((js.find? p).elim base yes).M.run w := by
  induction js with
  | nil => rfl
  | cons j js ih => cases h : p j <;> simp [scan,selects,h,List.find?,ih]
noncomputable def forward (q : ℕ) [Fact q.Prime] (m n : ℕ) := scan
  (fun j => ThresholdSpanRowBranch.select q m j.castSucc) (pass q m) (skip q m n) (List.finRange n)
noncomputable def back (q : ℕ) [Fact q.Prime] (m : ℕ) (j : Fin n) :=
  let ks := postSizes q m n
  seq (save ks (tuple [headCoeff q m n 0,.reg 2,headRhs q m n 0]) (ThresholdSpanRestoreTape.machine q j))
    (route (W q*n::ks) (tuple [.reg 2,.reg 0]))
noncomputable def backward (q : ℕ) [Fact q.Prime] (m n : ℕ) :=
  let ks := postSizes q m n
  let invalid := route ks (tuple [.literal [false],.reg 2])
  let keep := route ks (tuple [.reg 1,.reg 2])
  let base := ThresholdSpanSharedChoice.select q m (Fin.last n) invalid keep
  scan (fun j => ThresholdSpanSharedChoice.select q m j.castSucc) (back q m) base (List.finRange n)
noncomputable def spread (q m n : ℕ) :=
  route (outSize q n::dims q (m+1) n) (.cat (.framed (.reg 1)) (.reg 0))
noncomputable def step (q : ℕ) [Fact q.Prime] (m n : ℕ) (sub : Stage) :=
  seq (save (dims q (m+1) n) .input (seq (forward q m n) sub)) (seq (spread q m n) (backward q m n))
noncomputable def machine (q : ℕ) [Fact q.Prime] (n : ℕ) : ℕ → Stage
  | 0 => constant q 0 n true
  | m+1 => step q m n (machine q n m)

def tail (rs : Fin (m+1) → Row (ZMod q) n) (j : Option (Fin n)) (i : Fin m) :=
  j.elim (rs i.succ) (fun l => reduce (rs 0) l (rs i.succ))
theorem forward_run (rs : Fin (m+1) → Row (ZMod q) n) :
    (forward q m n).M.run (encodeTuple [data rs])=PMF.pure (encodeTuple [data (tail rs (pivot (rs 0)))]) := by
  unfold forward
  rw [scan_run _ (fun j => decide ((rs 0).1 j≠0)) _ (by
    intro j a b;simpa [aug] using ThresholdSpanRowBranch.run rs j.castSucc a b)]
  change ((pivot (rs 0)).elim (skip q m n) (pass q m)).M.run _=_
  cases h : pivot (rs 0) with
  | none => exact skip_run rs
  | some j => exact pass_run rs j (by simpa using List.find?_some h)
theorem back_run (rs : Fin (m+1) → Row (ZMod q) n) (ok : Bool) (x : Fin n → ZMod q) (j : Fin n) (nz : (rs 0).1 j≠0) :
    (back q m j).M.run (encodeTuple [data rs,[ok],pack (W q) x])=PMF.pure (output ok (ThresholdSpanReverseStack.restore x (rs 0,j))) := by
  let fs := [data rs,[ok],pack (W q) x]
  have sizes : fs.map List.length=postSizes q m n := by simp [fs,postSizes,data]
  have ex := extracted rs fs 0 rfl
  have h := save_run _ (tuple [headCoeff q m n 0,.reg 2,headRhs q m n 0]) _ fs _ sizes (by
    simp only [eval_tuple,List.map_cons,List.map_nil,ex.2.1,ex.2.2.1]
    exact ThresholdSpanRestoreTape.run (rs 0) x j nz)
  rw [back,followed _ _ _ _ h,route_run _ _ _ (by simp [sizes])]
  simp [fs,output,eval_tuple,eval]
theorem law (rs : Fin m → Row (ZMod q) n) : Runs (machine q n m) rs := by
  induction m with
  | zero => exact ⟨true,fun _ => 0,constant_run rs true,by simp [agrees,solve]⟩
  | succ m ih =>
    let p := pivot (rs 0)
    obtain ⟨ok,x,subrun,ag⟩ := ih (tail rs p)
    let fs := [data rs,[ok],pack (W q) x]
    have saveLaw := save_run (dims q (m+1) n) .input (seq (forward q m n) (machine q n m)) [data rs] (output ok x)
      (by simp [dims,data]) ((followed _ _ _ _ (forward_run rs)).trans subrun)
    have splitLaw := route_run (outSize q n::dims q (m+1) n) (.cat (.framed (.reg 1)) (.reg 0))
      [output ok x,data rs] (by simp [ThresholdSpanSolverStep.length,dims,data])
    change (spread q m n).M.run _=PMF.pure (encodeTuple fs) at splitLaw
    have enter : (machine q n (m+1)).M.run (encodeTuple [data rs])=(backward q m n).M.run (encodeTuple fs) :=
      (followed _ _ _ _ saveLaw).trans (followed _ _ _ _ splitLaw)
    let ks := postSizes q m n
    let invalid := route ks (tuple [.literal [false],.reg 2])
    let keep := route ks (tuple [.reg 1,.reg 2])
    have pick := scan_run (fun (j : Fin n) => ThresholdSpanSharedChoice.select q m j.castSucc)
      (fun j => decide ((rs 0).1 j≠0)) (encodeTuple fs) (by
        intro j a b;simpa only [aug,Fin.lastCases_castSucc,decide_eq_true_eq] using ThresholdSpanSharedChoice.run rs ok x j.castSucc a b)
      (back q m) (ThresholdSpanSharedChoice.select q m (Fin.last n) invalid keep) (List.finRange n)
    change (backward q m n).M.run _=(p.elim (ThresholdSpanSharedChoice.select q m (Fin.last n) invalid keep) (back q m)).M.run _ at pick
    have sizes : fs.map List.length=ks := by simp [fs,ks,postSizes,data]
    unfold agrees at ag
    cases hp : p with
    | none =>
      have br := ThresholdSpanSharedChoice.run rs ok x (Fin.last n) invalid keep
      simp only [aug,Fin.lastCases_last] at br
      rw [hp] at pick ag
      have hn : pivot (rs 0)=none := hp
      by_cases nz : (rs 0).2≠0
      · rw [if_pos nz] at br
        refine ⟨false,x,enter.trans (pick.trans (br.trans (route_run ks _ fs sizes))),?_⟩
        simp [agrees,List.ofFn_succ,solve,hn,nz]
      · rw [if_neg nz] at br
        refine ⟨ok,x,enter.trans (pick.trans (br.trans (route_run ks _ fs sizes))),?_⟩
        rw [agrees,List.ofFn_succ,solve,hn,if_pos (not_ne_iff.mp nz)]
        exact ag
    | some j =>
      have hj : pivot (rs 0)=some j := hp
      rw [hp] at pick ag
      refine ⟨ok,ThresholdSpanReverseStack.restore x (rs 0,j),enter.trans (pick.trans (back_run rs ok x j (by simpa using List.find?_some hj))),?_⟩
      rw [agrees,List.ofFn_succ,solve,hj]
      simp only [List.map_ofFn]
      change (solve (List.ofFn (tail rs (some j)))).map _=_
      rw [ag]
      cases ok <;> rfl

noncomputable def factor (q : ℕ) [Fact q.Prime] (m n : ℕ) :=
  let ks := dims q (m+1) n
  let gather := RSAHashWires.Expr.cat (.framed .input) .input
  let cap := width (bytes ks) ks gather
  500000 * (500000*(route ks gather).bound * (Carry.onFirstFactor cap*(500000*(forward q m n).bound))) *
    (seq (spread q m n) (backward q m n)).bound

/-- All pivot dispatch occurs outside the recursive machine. Its certified
bound appears exactly once in the product for the enclosing row. -/
theorem step_bound (q : ℕ) [Fact q.Prime] (m n : ℕ) (sub : Stage) :
    (step q m n sub).bound=factor q m n*sub.bound := by
  unfold step factor save seq first
  dsimp only
  ring
end Foundations.ThresholdSpanSharedSolver
