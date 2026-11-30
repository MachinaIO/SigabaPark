import Definitions.Def_Foundations_IndexedTreeTranscript

open Foundations Foundations.IndexedSignatureTree 
variable {I K S W C : Type}

theorem solution (key : Node I → K × S) (serial : K → W) (hinj : Function.Injective serial)
    (verify : K → I → W → C → Prop) (log : List (List I × W))
    (m : W) (i : I) (rest : List I) (cs : List (K × C)) (last : Option C)
    (hdepth : ∀ e ∈ log, e.1.length = (i::rest).length)
    (fresh : ∀ e ∈ log, e.2 ≠ m) (ha : check serial verify m (key []).1 (i::rest) cs last) :
    ∃ u j w c, ¬issued key serial log u j w ∧ verify (key u).1 j w c := by
  exact Foundations.IndexedSignatureTree.first_forgery key serial hinj verify log m i rest cs last hdepth fresh ha
