import Definitions.Def_Foundations_SigmaBookBitmapCost

/-! Sample a fresh post-query continuation and run the online recorder on
those two tapes. The same source machine can run from any saved prefix
lengths, including when the marked query is the last verifier request. -/
namespace Foundations.SigmaBookRecordTapes
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout SigmaBookReplay SigmaBookBitmap MerkleBounds
noncomputable def recorder (A : Machine 1) (x : List Bool) (i : Lengths) (B h : ℕ) :=
  (sampler i).M.andThenLin (bitmap A x (i.coinsBefore+i.coinsAfter) B h)
def splitTape (B h : ℕ) (w : List Bool) : Fin B → C h := fun j k => w[j.val*h+k.val]?.getD false
theorem blocks_eq (B h : ℕ) (w : List Bool) (len : w.length=B*h) : full (splitTape B h w)=w := by
  let f := fun j : Fin (B*h) => w[j.val]?.getD false
  have e : List.ofFn f=w := by
    apply List.ext_getElem
    · simp [len]
    · intro k _ hk;simp [f,List.getElem?_eq_getElem hk]
  rw [List.ofFn_mul] at e
  exact e
end Foundations.SigmaBookRecordTapes
