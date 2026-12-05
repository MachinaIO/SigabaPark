import Definitions.Def_Foundations_IDGeneratedMarked
import Definitions.Def_Foundations_IDFiniteScore
/-! # Repeated impersonation reduces to a single honest verifier
Boneh–Shoup, Lemma 19.6. Among the explicit public marked-slot machines,
one achieves at least the repeated success probability divided by the number
of slots. Its choice precedes key generation and every transcript draw. -/
set_option maxRecDepth 16384
namespace Foundations.IDGeneratedGuess
open SigabaNeo Cslib IDRepeatedHost
open scoped ENNReal
attribute [local irreducible] IDGeneratedMarked.machine IDRepeatedHost.real IDRepeatedHost.external
theorem loss (p : ID.Params) (I : Impl ID.sig) (r h : ℕ) [NeZero r] (A : Machine 4)
    (keep : W → W → W) (g : W → W → W → W → Prop)
    (laws : ∀ k∈(ID.gen p I).support,IDDirectBridge.Laws p I h k.1 (keep k.1) (g k.1)) :
    let cfg := IDGeneratedSessions.config p I r h A
    ∃ j : Fin r, ((real r p I A).map (fun a => (winner a.2.2).isSome) true)/r ≤
      ((ID.exp p I ID.Attack.eavesdropping
        (IDGeneratedMarked.machine ⟨cfg,j,IDHonestReply.limit I⟩ A)).map (fun a => a.2.won) true) := by
  intro cfg
  obtain ⟨j,hj⟩ := IDFiniteScore.select (fun i : Fin r => external i p I A)
  refine ⟨j,((IDRepeatedHost.uniform p I A).trans hj).trans_eq ?_⟩
  let E := ID.exp p I ID.Attack.eavesdropping (IDGeneratedMarked.machine ⟨cfg,j,IDHonestReply.limit I⟩ A)
  let D := real r p I A
  have e : E=D.map (fun a => (a.1,a.2.2 j)) := IDGeneratedMarked.game p I r h A j keep g laws
  calc
    external j p I A true = D.map (fun a => (a.2.2 j).won) true :=
      congrArg (fun F : PMF Bool => F true) (selected j p I A)
    _ = ((D.map (fun a => (a.1,a.2.2 j))).map (fun a => a.2.won)) true := by
      rw [PMF.map_comp];rfl
    _ = (E.map (fun a => a.2.won)) true :=
      congrArg (fun F : PMF (W × ID.GameState) => F.map (fun a => a.2.won) true) e.symm
end Foundations.IDGeneratedGuess
