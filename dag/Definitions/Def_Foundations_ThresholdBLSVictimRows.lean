import Definitions.Def_Foundations_ThresholdBLSVictimPrefix
import Definitions.Def_Foundations_ThresholdBLSAccountSource

/-! Identify the rows returned by the bounded runtime scan with the selected portion of the honest roster. -/
namespace Foundations.ThresholdBLSVictimRows
open SigabaNeo Cslib ThresholdBLSVictimPrefix

theorem zip (w : ℕ) (x : W) (bs : W) (rows : List W) (h : bs.length≤rows.length) (len : ∀ y∈rows,y.length=w) :
    result w x bs rows.flatten=(List.zipWith (fun b y => if b then x else y) bs rows).flatten := by
  induction bs generalizing rows with
  | nil => rfl
  | cons b bs ih =>
    cases rows with
    | nil => simp at h
    | cons y ys =>
      have hy := len y (.head _)
      have take : (y++ys.flatten).take w=y := by rw [←hy,List.take_left]
      have drop : (y++ys.flatten).drop w=ys.flatten := by rw [←hy,List.drop_left]
      simp only [result,List.flatten_cons,take,drop,List.zipWith_cons_cons]
      rw [ih ys (by simpa using h) (fun z hz => len z (.tail _ hz))]

theorem rows {n N : ℕ} (h : n≤N) (w : ℕ) (x : W) (b : Fin n → Bool) (f : Fin N → W) (len : ∀ i,(f i).length=w) :
    result w x (List.ofFn b) (List.ofFn f).flatten=
      (List.ofFn (fun i => if b i then x else f (Fin.castLE h i))).flatten := by
  rw [zip _ _ _ _ (by simpa using h) (by intro y hy;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy;exact len j)]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hj;simp

theorem victim {c : ThresholdBLSSource.Choice} {v : Fin c.n} (ok : ThresholdBLSAccountSource.victim c=some v)
    (size : c.bits.length=c.n) : c.bits=List.ofFn fun i : Fin c.n => decide (i=v) := by
  classical
  have hv : (List.finRange c.n).filter (fun i => c.bits[i.val]?.getD false)=[v] := by
    unfold ThresholdBLSAccountSource.victim at ok
    split at ok <;> simp_all
  apply List.ext_getElem
  · simp [size]
  · intro i hi hj
    let j : Fin c.n := ⟨i,by omega⟩
    have mem := congrArg (fun xs : List (Fin c.n) => decide (j∈xs)) hv
    simpa [j,List.getElem?_eq_getElem hi] using mem

end Foundations.ThresholdBLSVictimRows
