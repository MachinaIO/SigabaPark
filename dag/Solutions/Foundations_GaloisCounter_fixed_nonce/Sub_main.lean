import Definitions.Def_Foundations_GaloisDomains

open Foundations Foundations.GaloisCounter Foundations.GaloisLengths

theorem solution {F : Type} [Field F] [DecidableEq F] [Fintype F] [CharP F 2]
    (block : Block ≃ F) (tag : (Length × Length) ↪ F) (f : Addr → F)
    (N : Nonce) (x : Input) (h : (x.ct.length+15)/16 ≤ 2^32-2) :
    let b := (x.ct.length+15)/16
    decrypt block tag f N (encrypt block tag f N x) = some x ∧
      (calls N b).length = b+2 ∧ (calls N b).Nodup := by
  exact ⟨correct block tag f N x,count N _,separated N _ h⟩
