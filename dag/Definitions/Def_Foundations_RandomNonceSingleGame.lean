import Definitions.Def_Foundations_RandomNonceExposeProgram
import Definitions.Def_Foundations_MultiKeyFixedGame

namespace Foundations.RandomNonceSingleGame
set_option maxRecDepth 8192
open SigabaNeo Cslib MultiKeyChallenge

theorem caps {α : Type} (E : Cipher.Params) (J : Impl Cipher.sig) (cut Q U : ℕ)
    {P : Program α} {n : ℕ} (hp : ProbOracleComp.IsQueryBounded P n) (i : ℕ) (hi : i+n≤Q) (hu : Q≤U) :
    ProbOracleComp.runWith (oracle E J U cut) P i=ProbOracleComp.runWith (oracle E J Q cut) P i := by
  induction hp generalizing i with
  | pure a k => simp
  | liftBind o cont k _ ih =>
    cases o with
    | inl t =>
      change ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin t) >>= cont) i =
        ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin t) >>= cont) i
      rw [ProbOracleComp.runWith_sample_bind,ProbOracleComp.runWith_sample_bind]
      exact congrArg _ (funext fun z => ih z i hi)
    | inr q =>
      change i+(k+1)≤Q at hi
      change ProbOracleComp.runWith _ (ProbOracleComp.query (spec:=fun _ : Query => Word) q >>= cont) i =
        ProbOracleComp.runWith _ (ProbOracleComp.query (spec:=fun _ : Query => Word) q >>= cont) i
      have eq : oracle E J U cut q i=oracle E J Q cut q i := by
        simp only [oracle,if_pos (by omega : i < Q),if_pos (by omega : i < U)]
      rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,eq,ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query]
      apply Probability.PMF.bind_congr_on_support
      rintro ⟨w,u⟩ h
      have heq : u=i+1 := by
        simp only [oracle,if_pos (by omega : i<Q)] at h
        cases e : pair E q with
        | none =>
          have eq : (w,u)=([],i+1) := by simpa [e] using h
          exact congrArg Prod.snd eq
        | some xy =>
          rw [e,PMF.support_map] at h
          obtain ⟨_,_,e⟩ := h
          exact (congrArg Prod.snd e).symm
      subst u
      exact ih w (i+1) (by omega)

theorem reply_bound (E : Cipher.Params) (J : Impl Cipher.sig) (Q c : ℕ) (q : Query) (i : ℕ) (z : Word × ℕ)
    (hz : z∈(oracle E J Q c q i).support) : z.1.length≤(J.machine Cipher.Alg.enc).time := by
  unfold oracle at hz
  split at hz
  · cases h : pair E q with
    | none =>
      have e : z=([],i+1) := by simpa [h] using hz
      simp [e]
    | some xy =>
      rw [h,PMF.support_map] at hz
      obtain ⟨w,hw,rfl⟩ := hz
      exact MultiKeyFixedGame.cipher_len _ _ _ _ hw
  · have e : z=([],i) := by simpa using hz
    simp [e]

noncomputable def adapter (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (A : Machine 1) :=
  RandomNonceExposeMachine.machine s F E (J.machine Cipher.Alg.enc).time A

noncomputable def single (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (A : Machine 1) (j : ℕ) :=
  MultiKeyFixedIndex.machine E J (J.machine Cipher.Alg.enc).time j (adapter s F E J A)

theorem abstract_eq (E : Cipher.Params) (J : Impl Cipher.sig) (D : Machine 1) (P : Program Word)
    (Q j : ℕ) (b : Bool) (hP : ProbOracleComp.IsQueryBounded P Q)
    (hrun : ∀ U, game E J U (cut j b) D=ProbOracleComp.runWith (oracle E J U (cut j b)) P 0) :
    outputsOne (Cipher.ssExp E J b (MultiKeyFixedIndex.machine E J (J.machine Cipher.Alg.enc).time j D)) =
      outputsOne (MultiKeyProgramHybrid.oneGame E J P Q j b) := by
  let U := max Q D.time
  have hD := (Turing.MultiTapePTM.query_bounds_runOracle D.machine D.time (Cipher.paramsWord E)).1.mono (Nat.le_max_right Q D.time)
  have sim := MultiKeyFixedGame.ss_output E J D j U b hD
  have hp := (hrun U).trans (caps E J (cut j b) Q U hP 0 (by simp) (Nat.le_max_left Q D.time))
  have e : MultiKeyProgramHybrid.oneGame E J P Q j b = ProbOracleComp.runWith (oracle E J Q (cut j b)) P 0 := by
    unfold MultiKeyProgramHybrid.oneGame
    rw [←PMF.map_bind,resample,MultiKeyChallenge.simulate E J Q j b P 0 false (fun _ => rfl)]
  exact (probability _).trans ((congrArg (fun d : PMF Word => (d [true]).toReal)
    (sim.trans (congrArg (PMF.map Prod.fst) (hp.trans e.symm)))).trans (probability _).symm)

theorem experiment_eq (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (A : Machine 1)
    (j : ℕ) (b : Bool) :
    outputsOne (Cipher.ssExp E J b (single s F E J A j)) =
      outputsOne (MultiKeyProgramHybrid.oneGame E J (RandomNonceExposeProgram.prog s F E A) A.time j b) := by
  apply abstract_eq E J (adapter s F E J A) (RandomNonceExposeProgram.prog s F E A) A.time j b
    (RandomNonceExposeProgram.calls s F E A)
  intro U
  exact RandomNonceExposeProgram.run s F E (J.machine Cipher.Alg.enc).time A (oracle E J U (cut j b))
    (reply_bound E J U (cut j b)) 0 (Cipher.paramsWord E)

end Foundations.RandomNonceSingleGame
