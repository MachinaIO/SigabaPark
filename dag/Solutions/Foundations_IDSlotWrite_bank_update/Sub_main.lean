import Definitions.Def_Foundations_IDSlotWrite

open SigabaNeo Cslib Turing.MultiTapeTM Foundations Foundations.IDSlotWrite

/-- Replace one variable-width verifier record and preserve the prefix and suffix on tapes. -/
theorem solution (N r j : ℕ) (l : List W) (v : W) (hj : j≤r) (valid : j<l.length)
    (hm : j≤N) (hw : (encodeTuple l).length≤N) (hv : v.length≤N) :
    (stage N r).M.run (encodeTuple [unary j,encodeTuple l,v])=PMF.pure (encodeTuple (l.set j v)) := by
  exact IDSlotWrite.law N r j l v hj valid hm hw hv
