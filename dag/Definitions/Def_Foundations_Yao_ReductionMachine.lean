import Definitions.Def_Foundations_Yao_ReductionPrefix
import Definitions.Def_Foundations_InlineForward

/-!
# Inlining a Yao one-shot forwarding handler

Given a routine realizing a single hybrid query, this constructs the outer reduction,
fixes the simulated input, proves its exact law for every host oracle, and charges its
cost. The construction of the query routine and a uniform bound on its cost remain open.
-/

namespace Foundations.Yao

open SigabaNeo SigabaNeo.Inline Relay InlineFwd Garbling

/-- The inner one-shot state and the unit host state, in the joint oracle format. -/
noncomputable def jointStep (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (j : ℕ) (b : Bool) (h : List Bool → List Bool) :
    Fin 1 × List Bool → StateT (Bool × Unit) PMF (List Bool) := fun q s =>
  ((oneShot p (fun f x => stepAns p ι κ F f (val f x) j h) b) q s.1).map
    fun r => (r.1, r.2, ())

variable {m : ℕ}

/-- A handler is entered with the query on its first tape and the one-shot state
encoded by one bit. It may submit PRF queries to the host. -/
def StepHandlerRuns (H : FwdRoutine (m + 3) 1) (p : Params) (ι κ : ℕ)
    (F : List Bool → List Bool → List Bool) (j : ℕ) (b : Bool) (T : ℕ) : Prop :=
  ∀ (h : List Bool → List Bool) (q : List Bool) (s : Bool), q.length ≤ T →
    FwdRuns (PRF.evalOracle (ι + 3) fun z => PMF.pure (h z)) H (layout q [] [s])
      (fun t => (jointStep p ι κ F j b h (0, q) (s, t)).map fun r =>
        (layout q r.1 [r.2.1], r.2.2))

noncomputable def reductionMachine (H : FwdRoutine (m + 3) 1) (p : Params) (κ : ℕ)
    (A : Machine 1) : Machine 1 :=
  fwdMachine (fun _ : Fin 1 => H) (A.fixInput (paramsWord p)) [false] H.time (stepReplyBound p κ)

theorem reductionLaw_reductionMachine (H : FwdRoutine (m + 3) 1) (p : Params) (ι κ k : ℕ)
    (F : List Bool → List Bool → List Bool) (A : Machine 1) (j : Fin (nW p)) (b : Bool)
    (hh : StepHandlerRuns H p ι κ F j b A.time) :
    ReductionLaw p ι κ F k A (reductionMachine H p κ A) j b := by
  intro h
  let ans := fun f x => stepAns p ι κ F f (val f x) j h
  let O := PRF.evalOracle (ι + 3) fun z => PMF.pure (h z)
  let J := jointStep p ι κ F j b h
  have hJ := Relay.runWith_stateMap (oneShot p ans b) J (fun s => (s, ()))
    (fun _ _ => rfl) (A.machine.runOracle A.time (paramsWord p)) false
  change A.runWith J (paramsWord p) (false, ()) =
    (A.runWith (oneShot p ans b) (paramsWord p) false).map _ at hJ
  unfold reductionMachine
  rw [runWith_fwdMachine (fun _ : Fin 1 => H) _ _ _ _ O (fun s : Bool => [s])
    (fun _ => True) J (fun _ => le_rfl) (fun o q s hq _ => by
      have ho : o = 0 := Subsingleton.elim _ _
      subst o
      exact hh h q s hq) (fun o q s t _ _ r hr => by
      change r ∈ (PMF.map _ ((oneShot p ans b) (o,q) s)).support at hr
      rw [PMF.mem_support_map_iff] at hr
      obtain ⟨z,hz,rfl⟩ := hr
      exact ⟨trivial, oneShot_step_length_le p ι κ F j h b s (o,q) z hz⟩)
    false trivial rfl _ (), Machine.runWith_fixInput, hJ, PMF.map_comp, PMF.map_comp]
  rfl

theorem cost_reductionMachine (H : FwdRoutine (m + 3) 1) (p : Params) (κ : ℕ) (A : Machine 1) :
    (reductionMachine H p κ A).cost ≤
      (fwdFactor0 (fun _ : Fin 1 => H) H.time (stepReplyBound p κ) 1 * wsFactor 1 *
        fixFactor (paramsWord p).length) * A.cost := by
  apply (cost_fwdMachine_le (fun _ : Fin 1 => H) (A.fixInput (paramsWord p)) [false]
    H.time (stepReplyBound p κ)).trans
  rw [Nat.mul_assoc (fwdFactor0 _ _ _ _ * wsFactor 1)]
  exact Nat.mul_le_mul_left _ (A.cost_fixInput_le _)

end Foundations.Yao
