import Definitions.Def_Foundations_ElGamalBitCoins
import Definitions.Def_Foundations_ConversationHybridError

/-! # Clocked OR proofs of correctly encrypted bits, with explicit precision

The first move outputs a commitment and private state. The supplied response
arithmetic is invoked only after an externally supplied challenge. All three
independent modular draws use one tape and the same publicInput precision. -/
namespace Foundations.ElGamalBitMachines
open SigabaNeo Cslib Probability.PMF ElGamalStatementSigma ElGamalBitCoins LinearSigma.Generic Turing.MultiTapeTM
variable {q : ℕ} [Fact q.Prime] {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
abbrev Statement (G : Type) := ElGamalStatementSigma.Cipher G
abbrev Msg (G : Type) := (G × G) × G × G
abbrev Answer (q : ℕ) := Z q × Z q × Z q

structure Arithmetic (g : G) (t : ℕ) where
  cap : ℕ
  input : Witness q → Statement G → Word
  publicInput : Statement G → Z q → Word
  request : Word → Z q → Word
  packet : Msg G × Word → Word
  privateData : Witness q → Coins q → Word
  unpackCommit : Word → Msg G × Word
  unpackResponse : Word → Answer q
  unpackSim : Word → View G q
  commitEval : Machine
  responseEval : Machine
  simEval : Machine
  fitted : ∀ x y,(frame []++input x y).length ≤ cap
  simFitted : ∀ y c,(frame []++publicInput y c).length ≤ cap
  packet_ok : ∀ z, unpackCommit (packet z)=z
  commit_law : ∀ x y (w : Word),w.length=t*3 →
    let r := LinearSigma.unpack q t 3 w
    commitEval.run (frame w++input x y) = PMF.pure (packet (commit g x y r,privateData x r))
  response_law : ∀ x r c,(responseEval.run (request (privateData x r) c)).map unpackResponse = PMF.pure (response x r c)
  sim_law : ∀ y c (w : Word), w.length=t*3 →
    (simEval.run (frame w++publicInput y c)).map unpackSim = PMF.pure (simulate g y c (LinearSigma.unpack q t 3 w))

variable {g : G} {t : ℕ} (A : Arithmetic (q:=q) g t)
noncomputable def proposer := SigmaVectorContinuation.machine 3 t A.cap A.commitEval
noncomputable def simulator := SigmaVectorContinuation.machine 3 t A.cap A.simEval
noncomputable def real (x : Witness q) (y : Statement G) (c : Z q) :=
  ((proposer A).run (frame []++A.input x y)).bind fun p =>
    ((A.responseEval.run (A.request (A.unpackCommit p).2 c)).map A.unpackResponse).map ((A.unpackCommit p).1,·)
noncomputable def sim (y : Statement G) (c : Z q) :=
  ((simulator A).run (frame []++A.publicInput y c)).map A.unpackSim

theorem real_law (x : Witness q) (y : Statement G) (c : Z q) :
    real A x y c = (LinearSigma.draws q t 3).map fun r => (commit g x y r,response x r c) := by
  rw [real,proposer,SigmaVectorContinuation.machine,Machine.run_andThenLin,Carry.run_onFirst _ _ _ _ (A.fitted x y),
    bits_run,PMF.bind_map,PMF.bind_bind,← LinearSigma.unpack_uniform,PMF.map_comp,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  simp only [Function.comp_apply,A.commit_law x y w (BitString.length_of_mem_support_uniformList hw),PMF.pure_bind,
    A.packet_ok,A.response_law,PMF.pure_map]

theorem sim_law (y : Statement G) (c : Z q) :
    sim A y c = (LinearSigma.draws q t 3).map (simulate g y c) := by
  rw [sim,simulator,SigmaVectorContinuation.machine,Machine.run_andThenLin,Carry.run_onFirst _ _ _ _ (A.simFitted y c),
    bits_run,PMF.bind_map,PMF.map_bind,←LinearSigma.unpack_uniform,PMF.map_comp,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  exact A.sim_law y c w (BitString.length_of_mem_support_uniformList hw)

private theorem closeness (f : Coins q → View G q) :
    dist ((LinearSigma.draws q t 3).map f) ((uniformOfFintype _).map f) ≤
      3*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t) := by
  rw [SigmaVectorContinuation.draws_iid,←iid_uniformOfFintype]
  exact (dist_map_le ..).trans ((dist_iid_le ..).trans (mul_le_mul_of_nonneg_left
    (by simpa [LinearSigma.draw] using dist_map_natCast_uniformOfFintype_le (2^t) q) (by norm_num)))

theorem statistical (x : Witness q) (y : Statement G) (c : Z q)
    (hx : (bitP g (Function.Embedding.refl (Z q))).rel x (choices g y)) :
    dist (real A x y c) (sim A y c) ≤ 6*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t) := by
  have eq := (bit_laws g (Function.Embedding.refl (Z q))).2.2 x (choices g y) hx c
  rw [←ElGamalBitCoins.honest,←ElGamalBitCoins.simulator] at eq
  rw [real_law,sim_law]
  apply (dist_triangle _ ((uniformOfFintype _).map (simulate g y c)) _).trans
  have a := closeness (t:=t) (fun r => (commit g x y r,response x r c))
  have b := closeness (t:=t) (simulate g y c)
  rw [←eq] at a
  rw [dist_comm] at b
  linarith

theorem uniform : ∃ K : ℕ, ∀ {q t : ℕ} [Fact q.Prime] {G : Type} [Fintype G] [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] {g : G} (A : Arithmetic (q:=q) g t),
    (proposer A).cost+(simulator A).cost+A.responseEval.cost ≤
      K*(A.cap+1)*(t*3+1)^4*(A.commitEval.cost+A.simEval.cost)+A.responseEval.cost := by
  obtain ⟨K,h⟩ := SigmaVectorContinuation.uniform_cost
  refine ⟨K,?_⟩
  intro q t _ G _ _ _ _ g A
  rw [Nat.mul_add]
  exact Nat.add_le_add_right (Nat.add_le_add (h ..) (h ..)) _
end Foundations.ElGamalBitMachines
