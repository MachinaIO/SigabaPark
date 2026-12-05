import Definitions.Def_Foundations_BonehBoyenKDFTicket

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.KDFTicket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib PuncturedPoints
open RSAHashStages RSAHashWires ShamirRoot

theorem solution (P : CP) (p : IBE.Params) (C : Selective.Components) (H k : ℕ) (κ : F P)
    (E : Evaluator P.val) (wd : KDF.WellDefined (SelectiveKDF.params P H k) C.kdf)
    (fake b : Bool) (decode : Word → Option (F P)) (A : Machine 3) (out : Word × Option (F P × Bool)) :
    let client := SelectiveKDF.client P p C decode κ b A
    (((KDF.challenge (SelectiveKDF.params P H k) C.kdf fake).bind (format P H k κ E).M.run).bind
        (resume client)) (some out) =
      (P.val.q : ENNReal)⁻¹*SelectiveKDF.matched P H k C.kdf fake κ client out := by
  apply Foundations.BonehBoyen.KDFTicket.compiled <;> assumption
