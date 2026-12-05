import Definitions.Def_Foundations_BonehBoyenKDFTicket

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.KDFTicket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib PuncturedPoints
open RSAHashStages RSAHashWires ShamirRoot

theorem solution (P : CP) (H k s : ℕ) (κ : F P) (E : Evaluator P.val) (I : Impl KDF.sig)
    (secure : KDF.SecureKDF (SelectiveKDF.params P H k) I)
    (budget : 2^s*overhead P H k κ E≤2^H) (A : Machine) :
    let D := fun b => (KDF.challenge (SelectiveKDF.params P H k) I b).bind (format P H k κ E).M.run
    IndistBits s A.cost (A.acceptProb (D false)) (A.acceptProb (D true)) := by
  apply Foundations.BonehBoyen.KDFTicket.bits <;> assumption
