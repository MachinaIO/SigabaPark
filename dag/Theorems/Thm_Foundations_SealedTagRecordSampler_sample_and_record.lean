import Definitions.Def_Foundations_SealedTagRecordSampler

open Foundations SigabaNeo SealedTagOneSignature SealedTagRecordSampler

theorem Foundations.SealedTagRecordSampler.sample_and_record (B v n : ℕ) (keep : Bool) (m tag : W) (hv : v≤B) (hn : n≤B) (hm : m.length+tag.length≤B) :
    (machine B v n keep).run (encodeTuple [m,tag])=
    ((uniformWord v).bind fun iv => (uniformWord n).map fun pad =>
      let r := record keep m tag iv pad
      encodeTuple [wire r,SealedTagRecordTape.privateWord r]) ∧
    (SealedTagRecordSampler.machine B v n keep).cost≤SealedTagRecordSampler.budget B v n := by
  sorry
