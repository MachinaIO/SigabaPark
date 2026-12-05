import Definitions.Def_Foundations_SealedTagRecordSampler

open Foundations SigabaNeo SealedTagOneSignature SealedTagRecordSampler

theorem solution (B v n : ℕ) (keep : Bool) (m tag : W) (hv : v≤B) (hn : n≤B) (hm : m.length+tag.length≤B) :
    (machine B v n keep).run (encodeTuple [m,tag])=
    ((uniformWord v).bind fun iv => (uniformWord n).map fun pad =>
      let r := record keep m tag iv pad
      encodeTuple [wire r,SealedTagRecordTape.privateWord r]) ∧
    (SealedTagRecordSampler.machine B v n keep).cost≤SealedTagRecordSampler.budget B v n := by
  exact ⟨SealedTagRecordSampler.law B v n keep m tag hv hn hm,SealedTagRecordSampler.cost ..⟩
