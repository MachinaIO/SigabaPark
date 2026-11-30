import Definitions.Def_Foundations_EncodedPRFBudget

/-! # Adaptive finite-function PRF experiments on a clocked oracle machine
Ill-formed binary requests give the empty response. The same compiled reduction
works for every keyed-function distribution and the complete uniform ideal family. -/
namespace Foundations.EncodedPRFExperiment
open SigabaNeo SigabaNeo.Tape Cslib EncodedPRFForward

noncomputable def oracle {X Y : Type} {L : ℕ} (read : W → Option X) (reply : Y → Relay.WordLe L)
    (g : X → Y) : Fin 1 × W → StateT Unit PMF W := fun q s =>
  PMF.pure (((read q.2).map (fun x => (reply (g x)).val)).getD [],s)

noncomputable def experiment {X Y : Type} {L : ℕ} (read : W → Option X)
    (reply : Y → Relay.WordLe L) (A : Machine 1) (x : W) (F : PMF (X → Y)) : PMF W :=
  F.bind fun g => (A.runWith (oracle read reply g) x ()).map Prod.fst

theorem real {M X Y : Type} (E : M ↪ X) (read : W → Option M) (parse : W → Option X)
    (e : W → W) (P : Prog 6) (A : Machine 1) (B L : ℕ) (reply : Y → Relay.WordLe L)
    (hl : P.LoopFree) (hc : P.CoinFree) (he : clean P e A.time)
    (hb : ∀ q : W, q.length ≤ A.time → (e q).length ≤ B)
    (comm : ∀ q, parse (e q) = (read q).map E) (x : W) (F : PMF (X → Y)) :
    experiment parse reply (reduction P A B L) x F =
      experiment read reply A x (F.map fun g => g ∘ E) := by
  unfold experiment
  rw [PMF.bind_map]
  apply congrArg (PMF.bind F)
  funext g
  let O := oracle parse reply g
  have len (q : W) (s : Unit) (r : W × Unit) (hr : r ∈ (O (0,e q) s).support) :
      r.1.length ≤ L := by
    simp only [O,oracle,PMF.mem_support_pure_iff] at hr
    subst r
    cases h : parse (e q) with
    | none => simp
    | some v => exact (reply (g v)).property
  rw [machine_law O P e A B L hl hc he hb len]
  let O' := oracle read reply (g ∘ E)
  let project := fun s : Unit × Unit => s.2
  have eq (q : Fin 1 × W) (s : Unit × Unit) : O' q (project s) =
      ((joined O e) q s).map fun r => (r.1,project r.2) := by
    simp [O',O,joined,oracle,comm,Option.map_map,Function.comp_def,project]
  have h := Relay.runWith_stateMap (joined O e) O' project eq
    (A.machine.runOracle A.time x) ((),())
  change A.runWith O' x () = (A.runWith (joined O e) x ((),())).map _ at h
  change _ = (A.runWith O' x ()).map _
  rw [h,PMF.map_comp]

theorem ideal {M X Y : Type} [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (E : M ↪ X) (read : W → Option M) (parse : W → Option X)
    (e : W → W) (P : Prog 6) (A : Machine 1) (B L : ℕ) (reply : Y → Relay.WordLe L)
    (hl : P.LoopFree) (hc : P.CoinFree) (he : clean P e A.time)
    (hb : ∀ q : W, q.length ≤ A.time → (e q).length ≤ B)
    (comm : ∀ q, parse (e q) = (read q).map E) (x : W) :
    experiment parse reply (reduction P A B L) x (Probability.PMF.uniformOfFintype (X → Y)) =
      experiment read reply A x (Probability.PMF.uniformOfFintype (M → Y)) := by
  rw [real E read parse e P A B L reply hl hc he hb comm x]
  exact congrArg (experiment read reply A x) (Probability.PMF.uniformOfFintype_pi_map_comp_embedding E)

end Foundations.EncodedPRFExperiment
