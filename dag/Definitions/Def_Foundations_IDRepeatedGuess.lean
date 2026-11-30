import Definitions.Def_Foundations_IDRepeatedCoupling
import Definitions.Def_Foundations_SigmaMachineRewind
import Definitions.Def_Foundations_IDRelayGame
import Definitions.Def_Foundations_SigmaSelection
/-! # Guessing an accepting verifier in the native concurrent experiment
A successful run may have many accepted slots. Guessing the first accepting
slot gives the one-over-r lower bound even when the adversary keeps interacting
after winning. A separate bound uses the actual finite-bit index sampler. -/
namespace Foundations.IDRepeatedHost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib
open scoped ENNReal
def winner {r : ℕ} (s : Store r) := (List.finRange r).find? (fun j => (s j).won)
noncomputable def real (r : ℕ) (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) :=
  (ID.gen p I).bind fun k => A.runWith (host (r:=r) p I k.1 k.2) (IDRelayGame.input p k.1) (initial r)
noncomputable def external {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) :=
  (ID.gen p I).bind fun k => (A.runWith (embedded j p I k.1 k.2) (IDRelayGame.input p k.1)
    (mark j (initial r))).map (fun a => a.2.2.2.won)
theorem selected {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) :
    external j p I A=(real r p I A).map (fun a => (a.2.2 j).won) := by
  unfold external real
  simp only [coupling,PMF.map_bind,PMF.map_comp]
  rfl
theorem wins_iff {r : ℕ} (s : Store r) : (winner s).isSome=true ↔ ∃ j,(s j).won=true := by
  simp [winner,List.find?_isSome]
private theorem pick_hit {r : ℕ} (s : Store r) (j : Fin r) (eq : winner s=some j) : (s j).won=true :=
  List.find?_some (p:=fun i => (s i).won) eq
theorem uniform {r : ℕ} [NeZero r] (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) :
    ((real r p I A).map (fun a => (winner a.2.2).isSome) true)/r ≤
      ((Probability.PMF.uniformOfFintype (Fin r)).bind (fun j => external j p I A) true) := by
  let D := real r p I A
  let pick := fun a : W × State r => winner a.2.2
  have eq := SigmaSelection.guess D pick (0 : Fin r)
  rw [Fintype.card_fin] at eq
  change (D.map (fun a => (pick a).isSome) true)/r≤_
  rw [←eq]
  unfold SigmaSelection.trial
  apply SigmaMachineRewind.mono_bind
  intro j _
  rw [selected]
  simp only [←PMF.bind_pure_comp]
  apply SigmaMachineRewind.mono_bind
  intro a _
  cases H : pick a with
  | none => simp [Function.comp_def,SigmaSelection.test,H,PMF.pure_apply]
  | some i =>
    by_cases hj : j=i
    · subst i
      simp [Function.comp_def,SigmaSelection.test,H,pick_hit _ _ H]
    · simp [Function.comp_def,SigmaSelection.test,H,hj,PMF.pure_apply]
end Foundations.IDRepeatedHost
