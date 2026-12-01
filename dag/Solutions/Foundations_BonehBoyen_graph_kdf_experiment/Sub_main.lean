import Definitions.Def_Foundations_BonehBoyenGraphKDF

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.GraphKDF
open SigabaNeo Cslib Pairing PuncturedPoints
open RSAHashStages RSAHashWires ShamirRoot

theorem solution (P : CP) (H k : ℕ) (κ : F P) (p : IBE.Params) (C : Selective.Components)
    (fake bit : Bool) (decode : Word → Option (F P)) (A : Machine 3) :
    let client := SelectiveKDF.client P p C decode κ bit A
    (KDF.challenge (params P H k κ) C.kdf fake).bind
      (SelectiveKDF.onTicket (fun _ _ => PMF.pure true) client) =
      (SelectiveKDF.matched P H k C.kdf fake κ client).map some :=
  Foundations.BonehBoyen.GraphKDF.adaptive P H k κ p C fake bit decode A
