import Definitions.Def_Foundations_IDPrivateInterpreter
import Definitions.Def_Foundations_IDGeneratedGuess
/-! # Repeated identification with arbitrary private verifier registers
The marked native machine is chosen before honest key generation. Its terminal
law is the marked marginal of the original repeated identification game. -/
namespace Foundations.IDPrivateGame
open SigabaNeo Cslib Turing IDHostCircuit IDPrivateCapacity IDPrivateInterpreter IDPrivateDelivery
open IDRepeatedHost (State Store publicHost ordinary real initial mark)
private theorem restrict {n : ℕ} {τ : Type} (A : Machine n) (O : Fin n × W → StateT τ PMF W) (x : W) :
    A.runWith O x=A.runWith (fun q => O (q.1,q.2.take A.time)) x := by
  funext s
  unfold Machine.runWith ProbOracleComp.runWith OracleComp.runWith
  apply congrFun
  let coins := fun n => StateT.lift (σ:=τ) (ProbComp.unifOracle n)
  change OracleComp.interpret (OracleComp.sumHandler coins O) _=OracleComp.interpret (OracleComp.sumHandler coins _) _
  apply OracleComp.QueriesSatisfy.interpret_congr (MultiTapePTM.query_bounds_runOracle A.machine A.time x).2
  intro q h;cases q with
  | inl _ => rfl
  | inr q => dsimp [OracleComp.sumHandler];rw [List.take_of_length_le h]
noncomputable def machine {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) :=
  IDPrivateBoot.machine (job p I A j) I (IDHonestReply.limit I) A
attribute [local irreducible] IDPrivateBoot.machine IDPrivateBoot.code
theorem fixed {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) (vk sk : W)
    (key : vk.length≤(I.machine ID.Alg.gen).time) :
    (machine j p I A).runWith (ordinary p I vk sk) (IDRelayGame.input p vk) {} =
      (A.runWith (IDRepeatedHost.host p I vk sk) (IDRelayGame.input p vk) (initial r)).map (fun a => (a.1,a.2.2 j)) := by
  let i := job p I A j
  let x := IDRelayGame.input p vk
  let v := mark j (initial r)
  let O := ordinary p I vk sk
  let R := IDRawWrapper.joint (IDPrivateBoot.code i I (IDHonestReply.limit I)) O
  let H := publicHost O j p I vk
  have erased : Function.update (fun _ : Fin r => ({} : ID.GameState)) j {}=(fun _ => {}) := by
    funext k;by_cases e : k=j <;> simp [Function.update_apply,e]
  have init : localState v=initial r := by simp [localState,v,mark,initial,erased]
  have valid : IDPrivateHostInv.Valid I j v := by
    refine ⟨init ▸ IDPrivateHostSpace.fresh I j,⟨rfl,by change 0≤1;decide⟩⟩
  have base := fits p I A j vk [] [] false (initial r).2 key
    (fun _ => (IDPrivateEvolution.empty I).2) (Nat.zero_le _) (Nat.zero_le _)
  have same : project vk v=(IDPrivateRouter.state vk false (IDPrivateBoot.empty r),({} : ID.GameState)) := by
    simp [project,init,IDPrivateAnswers.saved,initial,IDPrivateProjection.encode,IDPrivateProjection.register,IDPrivateBoot.empty,v,mark,localState]
  have law := SchnorrID.runWith_stateMap_inv
    (fun q : Fin 4 × W => H (q.1,q.2.take A.time)) (fun q : Fin 4 × W => R (q.1,q.2.take A.time))
    (project vk) (IDPrivateHostInv.Valid I j)
    (fun q s hs => step p I A j vk sk key q.1 _ (List.length_take_le ..) s hs)
    (fun q s hs a ha => IDPrivateHostInv.next i p I vk sk q.1 _ s hs a ha)
    (A.machine.runOracle A.time x) v valid
  change A.runWith _ x (project vk v)=(A.runWith _ x v).map _ at law
  rw [←restrict A R x,←restrict A H x] at law
  rw [machine,IDPrivateBoot.run _ _ _ _ _ _ base.1]
  change (A.runWith R x (IDPrivateRouter.state vk false (IDPrivateBoot.empty r),{})).map _=_
  rw [←same,law]
  change ((A.runWith (publicHost O j p I vk) x (mark j (initial r))).map _).map _=_
  rw [IDRepeatedHost.public_coupling,PMF.map_comp,PMF.map_comp];rfl
theorem game {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) :
    ID.exp p I ID.Attack.eavesdropping (machine j p I A)=(real r p I A).map (fun a => (a.1,a.2.2 j)) := by
  rw [real,PMF.map_bind]
  unfold ID.exp
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  exact fixed j p I A k.1 k.2 (IDGeneratedSessions.fits p I k hk)
open scoped ENNReal
theorem loss (p : ID.Params) (I : Impl ID.sig) (r : ℕ) [NeZero r] (A : Machine 4) :
    ∃ j : Fin r,((real r p I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome) true)/r ≤
      (ID.exp p I ID.Attack.eavesdropping (machine j p I A)).map (fun a => a.2.won) true := by
  obtain ⟨j,hj⟩ := IDFiniteScore.select (fun i : Fin r => IDRepeatedHost.external i p I A)
  refine ⟨j,((IDRepeatedHost.uniform p I A).trans hj).trans_eq ?_⟩
  rw [game,PMF.map_comp]
  exact congrArg (fun t : PMF Bool => t true) (IDRepeatedHost.selected j p I A)
end Foundations.IDPrivateGame
