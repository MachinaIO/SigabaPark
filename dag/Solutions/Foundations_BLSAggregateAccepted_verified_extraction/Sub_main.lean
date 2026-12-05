import Definitions.Def_Foundations_BLSAggregateAccepted

open SigabaNeo Foundations Foundations.ROM Foundations.Pairing Foundations.BLSGroupROM
open Foundations.BLSAggregateROM Foundations.BLSAggregateWire Foundations.BLSAggregateAccepted

theorem solution {I : Type} [Fintype I] [DecidableEq I] (P : Pairing.Certified.Params) (pop : Bool) (T : BLSArithmetic.Transfer P) (a b : Scalar P)
    (marks : I → Bool) (H : Hash (I:=I) P) (J : PopHash P) (ss : List (Submitted P I)) (sig : Word)
    (accepts : aggregateAccepts P pop (table P pop a b marks H) (ss.map Prod.fst) sig)
    (proofs : ∀ s ∈ ss, pop = true →
      BLSArithmetic.Accepts P (exponentOf P s.1.1) (popTable P a b J s.1.1) s.2)
    (marked : ∃ s ∈ ss, s.1.1 = key P a ∧ marks s.1.2 = true)
    (bounded : ss.length<P.val.q) :
    extractWire P T pop (ss.map (wire P pop (key P a).val marks H J)) sig =
      PMF.pure (P.val.g1 (a.val*b.val%P.val.q)) := by
  exact extract_accepted P pop T a b marks H J ss sig accepts proofs marked bounded
