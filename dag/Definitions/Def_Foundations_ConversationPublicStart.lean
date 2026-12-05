import Definitions.Def_Foundations_ConversationForkCost
import Definitions.Def_Foundations_ConversationIDBounds

/-! # Sampling simulated views from only the public instance before a rewind -/
namespace Foundations.ConversationPublicStart
open SigabaNeo Cslib Probability Probability.PMF ConversationBatch Turing.MultiTapeTM
open TranscriptHybrid (draws)
variable {K V S C B Y : Type} {q r t Q : ℕ} [NeZero q] [Fintype C] [Nonempty C] [DecidableEq C]
variable {e : ZMod q ≃ C} {A : S → ConversationForkTape.Vec r C → ConversationForkTape.Result r B}
variable {out : Option (Fin r × B × B) → Y} (P : ConversationForkTape.Ports r t e A out)

theorem tuples {J : Type} (μ : PMF V) (n : ℕ) (f : List V → PMF J) :
    draws μ n f = (iid μ n).bind (fun v => f (List.ofFn v)) := by
  induction n generalizing f with
  | zero => simp [draws,iid]
  | succ n ih =>
    simp only [draws,iid,monad_bind_eq_bind,PMF.bind_bind,PMF.bind_map,Function.comp_def]
    congr 1; funext v
    rw [ih]
    simp [List.ofFn_succ]

structure Samplers (Q : ℕ) (key : K → W) (view : V → W) (sim : K → PMF V)
    (start : K → (Fin Q → V) → PMF S) where
  sampler : Machine
  initializer : Machine
  width : ℕ
  fits : sampler.time ≤ width
  key_fits : ∀ k,(key k).length ≤ width
  sim_law : ∀ k,sampler.run (key k) = (sim k).map view
  init_law : ∀ k vs,initializer.run (encodeTuple ([key k,[]] ++ (List.ofFn vs).map view)) =
    (start k vs).map fun s => frame []++P.state s

variable {key : K → W} {view : V → W} {sim : K → PMF V} {start : K → (Fin Q → V) → PMF S}
variable (N : Samplers P Q key view sim start)
noncomputable def boot := ConversationQueue.machine N.sampler N.sampler N.initializer N.width 0 Q
noncomputable def machine := (boot P N).andThenLin (ConversationForkTape.machine P)

theorem boot_run (k : K) : (boot P N).run (encodeTuple [key k,[]]) =
    ((iid (sim k) Q).bind (start k)).map (fun s => frame []++P.state s) := by
  rw [boot,ConversationQueue.law _ _ _ _ _ _ _ _ N.fits N.fits (N.key_fits k) (by simp)]
  simp only [draws,List.append_nil,N.sim_law,tuples,iid_map,PMF.bind_map,Function.comp_def,PMF.map_bind]
  congr 1; funext a
  simpa [Function.comp_def] using N.init_law k a

attribute [local irreducible] boot ConversationForkTape.machine in
theorem law [Fintype V] [Fintype S] [Fintype Y] (k : K) (ideal : K → PMF V)
    (ε : ℝ) (err : dist (sim k) (ideal k) ≤ ε) :
    dist (((machine P N).run (encodeTuple [key k,[]])).map P.read)
      ((iid (ideal k) Q).bind fun v => (start k v).bind fun s => (Forking.fork (PMF.pure s) A).map out) ≤
      Q*ε+(r+r:ℕ)*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t) := by
  let natRun := fun s => ((ConversationForkTape.machine P).run (frame []++P.state s)).map P.read
  let idealRun := fun s => (Forking.fork (PMF.pure s) A).map out
  rw [machine,Machine.run_andThenLin,boot_run,PMF.bind_map,PMF.map_bind,PMF.bind_bind]
  change dist ((iid (sim k) Q).bind fun v => (start k v).bind natRun)
    ((iid (ideal k) Q).bind fun v => (start k v).bind idealRun) ≤ _
  apply (dist_triangle _ ((iid (ideal k) Q).bind fun v => (start k v).bind natRun) _).trans
  apply add_le_add
  · exact (dist_bind_le ..).trans ((dist_iid_le ..).trans (mul_le_mul_of_nonneg_left err (Nat.cast_nonneg Q)))
  · apply ConversationHybridError.mix
    intro v
    apply ConversationHybridError.mix
    exact ConversationForkTape.approximation P

end Foundations.ConversationPublicStart
