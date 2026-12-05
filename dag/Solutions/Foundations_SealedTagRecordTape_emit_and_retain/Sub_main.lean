import Definitions.Def_Foundations_SealedTagRecordTape

open Foundations SigabaNeo GGMHM SealedTagOneSignature SealedTagRecordTape

theorem solution (B : ℕ) (keep : Bool) (m tag iv pad : W) (hm : m.length+tag.length≤B) (hi : iv.length≤B) (hp : pad.length≤B) :
    let r := record keep m tag iv pad
    (machine B keep).run (encodeTuple [m,tag,iv,pad])=PMF.pure (encodeTuple [wire r,privateWord r]) ∧
    (machine B keep).cost ≤ KM*(1024*(B+1))^2 := by
  exact ⟨SealedTagRecordTape.law B keep m tag iv pad hm hi hp,SealedTagRecordTape.cost B keep⟩
