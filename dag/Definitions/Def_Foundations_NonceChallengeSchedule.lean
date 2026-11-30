import Definitions.Def_Foundations_NonceChallengeHost
import Definitions.Def_Foundations_RandomNonceSingleGame

namespace Foundations.NonceChallengeSchedule
open SigabaNeo Cslib NonceSealTape NonceChallengeWire
open MultiKeyChallenge (Program Query)
open NonceDerivedCipher (params)

noncomputable def action (p : NonceCipher.Params) (T R : ℕ) (q : Query) : StateT (List W) Program W := fun us =>
  let r := plan p T false false us q.2
  (fun a : W => (NonceChallengeReply.publish r.flag (a.take R),r.history)) <$> ProbOracleComp.query (0,r.host)

noncomputable def translate {α : Type} (p : NonceCipher.Params) (T R : ℕ) (P : Program α) :
    StateT (List W) Program α :=
  OracleComp.interpret (OracleComp.sumHandler
    (fun j used => (fun a => (a,used)) <$> ProbOracleComp.sample (ProbComp.unifFin j)) (action p T R)) P

theorem count {α : Type} (p : NonceCipher.Params) (T R : ℕ) {P : Program α} {Q : ℕ}
    (h : ProbOracleComp.IsQueryBounded P Q) (us : List W) :
    ProbOracleComp.IsQueryBounded (translate p T R P us) Q := by
  induction h generalizing us with
  | pure a j => exact .pure _ _
  | liftBind q cont j _ ih =>
    cases q with
    | inl k =>
      change OracleComp.IsCostBounded _ ((((fun a => (a,us)) <$> ProbOracleComp.sample (ProbComp.unifFin k)) >>= _)) j
      rw [bind_map_left]
      exact OracleComp.IsCostBounded.liftBind (.inl k) _ _ (fun a => ih a us)
    | inr q =>
      change OracleComp.IsCostBounded _ (action p T R q us >>= _) (j+1)
      simp only [action,bind_map_left]
      exact OracleComp.IsCostBounded.liftBind (.inr _) _ j (fun w => ih _ _)

theorem sim {α σ : Type} (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (T R : ℕ)
    (O : Query → StateT σ PMF W) (P : Program α) (us : List W) (u : σ) :
    (ProbOracleComp.runWith O (translate p T R P us) u).map (fun z => (z.1.1,z.1.2,z.2)) =
      ProbOracleComp.runWith (NonceChallengeExchange.joint p E J T R false false O) P (us,u) := by
  induction P using ProbOracleComp.induction generalizing us u with
  | pure a => change (ProbOracleComp.runWith _ (pure (a,us)) u).map _ = _;simp
  | sample_bind j cont ih =>
    simp only [translate,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,ProbComp.unifFin,OracleComp.interpret_query]
    change (ProbOracleComp.runWith _ ((((fun a => (a,us)) <$> ProbOracleComp.sample (ProbComp.unifFin j)) >>= _)) u).map _ = _
    rw [bind_map_left,ProbOracleComp.runWith_sample_bind,PMF.map_bind,ProbOracleComp.runWith_sample_bind]
    exact congrArg _ (funext fun a => ih a us u)
  | query_bind q cont ih =>
    change (ProbOracleComp.runWith _ (action p T R q us >>= _) u).map _ = _
    rw [ProbOracleComp.runWith_bind,PMF.map_bind,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query]
    simp only [action,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,NonceChallengeExchange.joint,
      NonceChallengeExchange.answer,Bool.false_eq_true,ite_false,PMF.pure_map,PMF.bind_map,Function.comp_def,
      PMF.bind_bind,PMF.pure_bind]
    exact congrArg _ (funext fun z => ih _ _ z.2)

noncomputable def program (p : NonceCipher.Params) (R : ℕ) (A : Machine 1) : Program W :=
  Prod.fst <$> translate p A.time R (A.machine.runOracle A.time (NonceCipher.paramsWord p)) []

theorem calls (p : NonceCipher.Params) (R : ℕ) (A : Machine 1) :
    ProbOracleComp.IsQueryBounded (program p R A) A.time := by
  unfold program
  rw [←bind_pure_comp]
  exact OracleComp.IsCostBounded.bind (count _ _ _ (Turing.MultiTapePTM.query_bounds_runOracle ..).1 []) (m:=0) (fun _ => .pure _ _)

theorem run {σ : Type} (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (R : ℕ)
    (A : Machine 1) (O : Query → StateT σ PMF W) (x : W) (u : σ) :
    (NonceChallengeHost.machine p E J R false false A).runWith O x u =
      ProbOracleComp.runWith O (program p R A) u := by
  rw [NonceChallengeHost.machine,Machine.runWith_fixInput,NonceChallengeAdaptive.run,Machine.runWith,←sim,
    program,ProbOracleComp.runWith_map,PMF.map_comp]
  rfl

noncomputable def single (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (A : Machine 1) (j : ℕ) :=
  let R := (J.machine Cipher.Alg.enc).time
  MultiKeyFixedIndex.machine E J R j (NonceChallengeHost.machine p E J R false false A)

theorem single_game (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (A : Machine 1) (j : ℕ) (b : Bool) :
    outputsOne (Cipher.ssExp E J b (single p E J A j)) =
      outputsOne (MultiKeyProgramHybrid.oneGame E J (program p (J.machine Cipher.Alg.enc).time A) A.time j b) := by
  apply RandomNonceSingleGame.abstract_eq _ _ _ _ _ _ _ (calls ..)
  intro U
  exact run p E J _ A _ _ _

end Foundations.NonceChallengeSchedule
