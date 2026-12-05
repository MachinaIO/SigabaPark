import Definitions.Def_Foundations_IDSlotTransition

open SigabaNeo Cslib Turing.MultiTapeTM Foundations Foundations.IDSlotTransition Foundations.IDNormalSlot Foundations.IDHostCircuit
open Foundations.IDRequestRoute (slot)

/-- Normalized verifier slot update on delivered challenge or verdict, including malformed finishes and reused slots. -/
theorem solution {h : ℕ} (opening : Bool) (st : Slot h) (q : W) (c : IDNamedFork.C h) (hit : Bool) (N : ℕ)
    (len : (inp st q (List.ofFn c) hit).length≤N) :
    ((gate opening).gate N).M.run (inp st q (List.ofFn c) hit)=
      PMF.pure (let u := transfer opening st q c hit;encodeTuple [u.1,slot u.2]) := by
  exact IDSlotTransition.execution opening st q c hit N len
