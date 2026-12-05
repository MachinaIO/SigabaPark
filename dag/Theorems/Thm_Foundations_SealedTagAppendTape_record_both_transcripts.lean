import Definitions.Def_Foundations_SealedTagAppendTape

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP ElGamalM GGMHM SealedTagOneSignature
open SealedTagHistorySearch (packed)
open SealedTagRecordTape (privateWord)
open Foundations.SealedTagAppendTape

theorem Foundations.SealedTagAppendTape.record_both_transcripts (B : ℕ) (r : Row) (rs : History) (h₁ : (wire r).length≤B) (h₂ : (privateWord r).length≤B)
    (ht : rs.length≤B) (hp : (packed rs).length≤B) (hw : (publicLog rs).length≤B) :
    (machine B).run (encodeTuple [wire r,privateWord r,tally rs,packed rs,publicLog rs])=
      PMF.pure (encodeTuple [wire r,state (r::rs)]) := by
  sorry
