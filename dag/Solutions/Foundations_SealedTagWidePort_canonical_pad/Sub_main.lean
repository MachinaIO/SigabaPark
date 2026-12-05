import Definitions.Def_Foundations_SealedTagWidePort

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP ElGamalM
open Foundations.SealedTagWidePort

theorem solution (v d L m : ℕ) (hl : L≤2^d) (hd : 0<v+d) (iv : BitString v) (f : PRF.Funs (v+d) m) :
    expanded v d L m hl (fun w => PRF.funWord (f (PRF.wordFun (v+d) w))) (PRF.funWord iv)=
      PRF.funWord (SealedTagCounterRows.wide v d L m hl f iv) := by
  exact SealedTagWidePort.canonical v d L m hl hd iv f
