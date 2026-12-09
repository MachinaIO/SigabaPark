import Definitions.Def_Foundations_OneAssociatedUnion

open Foundations
open Cslib SigabaNeo OneAssociatedCandidate OneAssociatedSemantic OneAssociatedStop OneAssociatedGame AuthenticatedRejection RejectionGuess
open Foundations.OneAssociatedUnion

theorem solution {α : Type} (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (k : Key)
    (dom : Domain p E k.1) (off : OffDomain p M k.2) (b : Bool)
    {a : P 2 α} {n : ℕ} (limit : OracleComp.IsCostBounded RejectionGuess.charge a n) (rs : List Entry) :
    flag p E M k b a (rs.map cipher) false ≤ ∑ j ∈ Finset.range n, chances p E M k b a rs j := by
  exact OneAssociatedUnion.union p E M k dom off b limit rs
