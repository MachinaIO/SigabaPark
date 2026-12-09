import Definitions.Def_Foundations_IDResponseCheck

open SigabaNeo Cslib Turing.MultiTapeTM Foundations Foundations.IDResponseCheck Foundations.IDHostCircuit
open Classical

/-- The stored commitment and the acceptance decision are computed by the native ID algorithms on an external challenge. -/
theorem Foundations.IDResponseCheck.native_verifier (i : Arg) (s : Data i) :
    (test.gate i).M.run (inp.word i s)=PMF.pure (if s.good s.t (List.ofFn s.c) s.z then [true] else [false]) := by
  sorry
