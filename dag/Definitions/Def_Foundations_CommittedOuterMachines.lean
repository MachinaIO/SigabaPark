import Definitions.Def_Foundations_CommittedOuterCoins
import Definitions.Def_Foundations_CommittedCompiledCost

/-! # Finite-precision interactive committed-circuit and range transcripts

The first stage stores the extended witness and its independently sampled
nonce. Only the later response stage receives the challenge. The simulator
uses independent dummy bases, pads and response coordinates. -/
namespace Foundations.CommittedOuterMachines
open SigabaNeo Cslib Probability.PMF LinearSigma.Generic SigmaCircuit CommittedCircuitVector
open CommittedCircuit CommittedOuterCoins Turing.MultiTapeTM
variable {q n m : ℕ} [Fact q.Prime] {G V C : Type} [Fintype G] [Fintype V] [AddCommGroup G]
  [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V] [DecidableEq G] [DecidableEq V]
abbrev State (q n m : ℕ) := Extended q (n+1) m × Extended q (n+1) m
abbrev Msg (G V : Type) (m : ℕ) := Aux G m × Image G V m

structure Ops (g : G) (ι : C ↪ ZMod q) (t : ℕ) where
  cap : ℕ
  input : Assignment q n → Gates q n m V → Word
  simInput : Gates q n m V → C → Word
  responseInput : Word → C → Word
  saved : State q n m → Word
  pack : Msg G V m × Word → Word
  unpack : Word → Msg G V m × Word
  responseOutput : Word → Extended q (n+1) m
  simOutput : Word → Transcript q n m G V
  commitEval : Machine
  respondEval : Machine
  simEval : Machine
  valid : ∀ a,unpack (pack a)=a
  cap₁ : ∀ x F,(frame []++input x F).length ≤ cap
  cap₂ : ∀ F c,(frame []++simInput F c).length ≤ cap
  commit : ∀ x F (w : Word),w.length=t*((1+m)+k n m) →
    let z := CommittedOuterCoins.first g x F (LinearSigma.unpack q t ((1+m)+k n m) w)
    commitEval.run (frame w++input x F) = PMF.pure (pack (z.1,saved z.2))
  respond : ∀ s c,(respondEval.run (responseInput (saved s) c)).map responseOutput = PMF.pure (reply ι s c)
  simulator : ∀ F c (w : Word),w.length=t*((1+(m+m))+k n m) →
    (simEval.run (frame w++simInput F c)).map simOutput =
      PMF.pure (simulated g ι F c (LinearSigma.unpack q t ((1+(m+m))+k n m) w))

variable {g : G} {ι : C ↪ ZMod q} {t : ℕ} (E : Ops (n:=n) (m:=m) (V:=V) g ι t)
noncomputable def proposer := SigmaVectorContinuation.machine ((1+m)+k n m) t E.cap E.commitEval
noncomputable def simulator := SigmaVectorContinuation.machine ((1+(m+m))+k n m) t E.cap E.simEval
noncomputable def real (x : Assignment q n) (F : Gates q n m V) (c : C) :=
  ((proposer E).run (frame []++E.input x F)).bind fun p =>
    ((E.respondEval.run (E.responseInput (E.unpack p).2 c)).map E.responseOutput).map ((E.unpack p).1,·)
noncomputable def sim (F : Gates q n m V) (c : C) :=
  ((simulator E).run (frame []++E.simInput F c)).map E.simOutput

theorem honest (hg : Function.Bijective (fun a : ZMod q => a • g)) (x : Assignment q n)
    (F : Gates q n m V) (c : C) : dist (real E x F c) ((CommittedCircuitVector.protocol ι g).view x F c)
    ≤ ((1+m)+k n m:ℕ)*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t) := by
  let f := fun w => ((CommittedOuterCoins.first g x F w).1,reply ι (CommittedOuterCoins.first g x F w).2 c)
  have a : real E x F c = (LinearSigma.draws q t ((1+m)+k n m)).map f := by
    rw [real,proposer,SigmaVectorContinuation.machine,Machine.run_andThenLin,Carry.run_onFirst _ _ _ _ (E.cap₁ x F),
      bits_run,PMF.bind_map,PMF.bind_bind,←LinearSigma.unpack_uniform,PMF.map_comp,←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro w hw
    simp only [Function.comp_apply,E.commit x F w (BitString.length_of_mem_support_uniformList hw),
      PMF.pure_bind,E.valid,E.respond,PMF.pure_map,f]
  rw [a,←CommittedOuterCoins.real_law g ι hg x F c,SigmaVectorContinuation.draws_iid,←iid_uniformOfFintype]
  exact (dist_map_le ..).trans ((dist_iid_le ..).trans (mul_le_mul_of_nonneg_left
    (by simpa [LinearSigma.draw] using dist_map_natCast_uniformOfFintype_le (2^t) q) (Nat.cast_nonneg _)))

theorem simulated_law (hg : Function.Bijective (fun a : ZMod q => a • g))
    (F : Gates q n m V) (c : C) : dist (sim E F c) ((CommittedCircuitVector.protocol ι g).sim F c) ≤
    ((1+(m+m))+k n m:ℕ)*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t) :=
  CommittedAuxTape.realization _ _ (CommittedOuterCoins.sim_law g ι hg F c) t E.cap E.simEval
    (E.simInput F c) (E.cap₂ F c) E.simOutput (E.simulator F c)

theorem uniform : ∃ K : ℕ, ∀ {q n m t : ℕ} [Fact q.Prime] {G V C : Type} [Fintype G] [Fintype V]
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V] [DecidableEq G] [DecidableEq V]
    {g : G} {ι : C ↪ ZMod q} (E : Ops (n:=n) (m:=m) (V:=V) g ι t),
    (proposer E).cost+(simulator E).cost+E.respondEval.cost ≤
      K*(E.cap+1)*(t*((1+(m+m))+k n m)+1)^4*(E.commitEval.cost+E.simEval.cost)+E.respondEval.cost := by
  obtain ⟨K,h⟩ := SigmaVectorContinuation.uniform_cost
  refine ⟨K,?_⟩
  intro q n m t _ G V C _ _ _ _ _ _ _ _ g ι E
  rw [Nat.mul_add]
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ (h ..)
  apply (h ..).trans
  gcongr <;> omega
end Foundations.CommittedOuterMachines
