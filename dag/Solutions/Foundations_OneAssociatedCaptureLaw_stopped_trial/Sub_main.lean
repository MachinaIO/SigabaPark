import Definitions.Def_Foundations_OneAssociatedCaptureLaw

open Foundations
open Cslib SigabaNeo RejectionCIPhase RejectionCIForward OneAssociatedGame
open OneAssociatedSigningInline (host)
open OneAssociatedSemantic (P deny parse)
open OneAssociatedCandidate (Entry cipher)
open Foundations.OneAssociatedCaptureLaw

theorem solution {α σ : Type} (p : Params) (E : Impl Cipher.sig) (ke : W) (b : Bool) (O : Fin 1 × W → StateT σ PMF W)
    (T : ℕ) (a : P 2 α) (bound : a.QueriesSatisfy (fun q => q.2.length≤T)) (rs : List Entry) (j : ℕ) (u : σ) :
    (ProbOracleComp.runWith (OneAssociatedFrozenDriver.channel (host p E ke b O)) a (.inl j,rs.map cipher,u)).map (final T)=
      ProbOracleComp.runWith O (OneAssociatedStop.select p E ke b a rs j) u := by
  exact OneAssociatedCaptureLaw.equivalent p E ke b O T a bound rs j u
