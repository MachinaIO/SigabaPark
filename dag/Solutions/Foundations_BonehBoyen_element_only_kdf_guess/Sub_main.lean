import Definitions.Def_Foundations_BonehBoyenKDFGate

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.KDFGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Pairing PuncturedPoints BLSPairingCalls
open ShamirRoot RSAHashWires RSAHashStages

theorem solution (P : CP) (p : IBE.Params) (E : Evaluator P.val) (C : Selective.Components)
    (H k : ℕ) (fake b : Bool) (κ : F P) (decode : Word → Option (F P)) (A : Machine 3)
    (out : Word × Option (F P × Bool)) :
    let run := SelectiveKDF.client P p C decode κ b A
    ((KDF.challenge (SelectiveKDF.params P H k) C.kdf fake).bind
      (SelectiveKDF.onTicket (test P E κ) run)) (some out) =
      (P.val.q : ENNReal)⁻¹ * SelectiveKDF.matched P H k C.kdf fake κ run out := by
  apply Foundations.BonehBoyen.KDFGate.adaptive <;> assumption
