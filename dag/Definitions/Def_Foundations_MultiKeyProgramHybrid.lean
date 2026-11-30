import Definitions.Def_Foundations_MultiKeyAverage
import Definitions.Def_Foundations_MultiKeyLocalTape

/-! One fixed public challenge position suffices, including for query counts
that do not admit an exact bounded fair-coin uniform index sampler. -/
namespace Foundations.MultiKeyProgramHybrid
open SigabaNeo Cslib MultiKeyChallenge

noncomputable def step (p : Cipher.Params) (I : Impl Cipher.sig) (b : Bool) (q : Query) (s : Unit) :=
  CPACipher.cpaOracle p (Cipher.cipherLaw p I) b q s

theorem pair_msg (p : Cipher.Params) (b : Bool) (q : Query) :
    (pair p q).map (msg b) = CPACipher.lorPair p b q.2 := by
  unfold pair CPACipher.lorPair
  rcases h : decodeArgs 2 q.2 with _|⟨_|⟨x,_|⟨y,_|⟨z,zs⟩⟩⟩⟩ <;> try rfl
  by_cases hv : Cipher.IsMsg p x ∧ Cipher.IsMsg p y ∧ x.length=y.length <;> simp [hv,msg]

theorem ends {α : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (Q : ℕ) (b : Bool) {P : Program α}
    {R : ℕ} (hP : ProbOracleComp.IsQueryBounded P R) (i : ℕ) (hi : i+R≤Q) :
    (ProbOracleComp.runWith (oracle p I Q (if b then 0 else Q)) P i).map Prod.fst =
      (ProbOracleComp.runWith (step p I b) P ()).map Prod.fst := by
  induction hP generalizing i with
  | pure a j => simp
  | liftBind q cont j _ ih =>
    cases q with
    | inl k =>
      change (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) _).map _ = (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) ()).map Prod.fst
      rw [ProbOracleComp.runWith_sample_bind,PMF.map_bind,ProbOracleComp.runWith_sample_bind,PMF.map_bind]
      exact congrArg _ (funext fun z => ih z i hi)
    | inr q =>
      change i+(j+1) ≤ Q at hi
      change (ProbOracleComp.runWith _ (ProbOracleComp.query (spec := fun _ : Query => Word) q >>= cont) _).map _ = (ProbOracleComp.runWith _ (ProbOracleComp.query (spec := fun _ : Query => Word) q >>= cont) ()).map Prod.fst
      have hlt : i<Q := by omega
      have hd : decide ((if b then 0 else Q) ≤ i) = b := by cases b <;> simp_all [Nat.not_le_of_gt]
      rw [ProbOracleComp.runWith_bind,PMF.map_bind,ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_bind,PMF.map_bind,ProbOracleComp.runWith_query]
      simp only [step,CPACipher.cpaOracle,←pair_msg p b q,oracle,if_pos hlt,hd]
      cases hp : pair p q with
      | none => simpa using ih [] (i+1) (by omega)
      | some a =>
        simp only [Option.map_some,PMF.bind_map,Function.comp_def]
        exact congrArg _ (funext fun y => ih y (i+1) (by omega))

noncomputable def localGame (p : Cipher.Params) (I : Impl Cipher.sig) (P : Program Word) (b : Bool) :=
  ProbOracleComp.runWith (step p I b) P ()

noncomputable def oneGame (p : Cipher.Params) (I : Impl Cipher.sig) (P : Program Word) (Q j : ℕ) (b : Bool) :=
  (uniformWord p.keyLen).bind fun k =>
    (ProbOracleComp.runWith (Cipher.ssOracle p I b k) (translate p I Q j P 0) false).map Prod.fst

theorem gap (p : Cipher.Params) (I : Impl Cipher.sig) (P : Program Word) (Q : ℕ) (hQ : 0<Q)
    (hp : ProbOracleComp.IsQueryBounded P Q) :
    ∃ j : Fin Q, |outputsOne (localGame p I P false)-outputsOne (localGame p I P true)| ≤
      Q*|outputsOne (oneGame p I P Q j false)-outputsOne (oneGame p I P Q j true)| := by
  let a := fun c => outputsOne (ProbOracleComp.runWith (oracle p I Q c) P 0)
  have e (b : Bool) : outputsOne (localGame p I P b) = a (if b then 0 else Q) := by
    rw [localGame,probability]
    dsimp only [a]
    rw [probability,ends p I Q b hp 0 (by omega)]
  have d (j : ℕ) (b : Bool) : outputsOne (oneGame p I P Q j b) = a (cut j b) := by
    unfold oneGame
    rw [←PMF.map_bind,resample,simulate p I Q j b P 0 false (fun _ => rfl)]
  let ad := fun j : Fin Q => |a (j.val+1)-a j.val|
  have ne : (Finset.univ : Finset (Fin Q)).Nonempty := ⟨⟨0,hQ⟩,Finset.mem_univ _⟩
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image Finset.univ ad ne
  refine ⟨j,?_⟩
  rw [e,e,d,d]
  change |a Q-a 0| ≤ (Q:ℝ)*ad j
  have sum : ∑ i : Fin Q,(a (i.val+1)-a i.val) = a Q-a 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => a (i+1)-a i) Q,Finset.sum_range_sub]
  rw [←sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin Q,ad j := Finset.sum_le_sum fun i hi => hm i hi
    _ = _ := by simp

end Foundations.MultiKeyProgramHybrid
