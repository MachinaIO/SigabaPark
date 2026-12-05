import Definitions.Def_Foundations_MultiKeyChallenge

namespace Foundations.MultiKeyChallenge
open Cslib SigabaNeo

noncomputable def action (p : Cipher.Params) (I : Impl Cipher.sig) (Q j : ℕ) (q : Query) :
    StateT ℕ Program Word := fun i =>
  if i < Q then
    match pair p q with
    | none => pure ([],i+1)
    | some xy =>
      (fun y => (y,i+1)) <$> (if i = j then ProbOracleComp.query q else
        ProbOracleComp.sample (draw p I (msg (decide (j ≤ i)) xy)))
  else pure ([],i)

noncomputable def translate {α : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (Q j : ℕ) (P : Program α) :
    StateT ℕ Program α := OracleComp.interpret (OracleComp.sumHandler
      (fun n i => (fun a => (a,i)) <$> ProbOracleComp.sample (ProbComp.unifFin n)) (action p I Q j)) P

theorem translate_sample {α : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (Q j i n : ℕ)
    (cont : Fin (n+1) → Program α) :
    translate p I Q j (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) i =
      (ProbOracleComp.sample (ProbComp.unifFin n) >>= fun x => translate p I Q j (cont x) i) := by
  simp only [translate,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,ProbComp.unifFin,
    OracleComp.interpret_query]
  change (((fun a => (a,i)) <$> ProbOracleComp.sample (ProbComp.unifFin n)) >>= _) = _
  rw [bind_map_left];rfl

theorem translate_query {α : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (Q j i : ℕ)
    (q : Query) (cont : Word → Program α) :
    translate p I Q j (ProbOracleComp.query q >>= cont) i =
      (action p I Q j q i >>= fun a => translate p I Q j (cont a.1) a.2) := by
  simp only [translate,OracleComp.interpret_bind,ProbOracleComp.interpret_query];rfl

def cut (j : ℕ) (b : Bool) := if b then j else j+1

theorem simulate {α : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (Q j : ℕ) (b : Bool)
    (P : Program α) (i : ℕ) (used : Bool) (hu : i ≤ j → used = false) :
    (ProbOracleComp.runWith (once p (Cipher.cipherLaw p I) b) (translate p I Q j P i) used).map Prod.fst =
      ProbOracleComp.runWith (oracle p I Q (cut j b)) P i := by
  induction P using ProbOracleComp.induction generalizing i used with
  | pure a =>
    change (ProbOracleComp.runWith _ (pure (a,i)) used).map Prod.fst = _
    simp [PMF.pure_map]
  | sample_bind n cont ih =>
    rw [translate_sample,ProbOracleComp.runWith_sample_bind,PMF.map_bind,ProbOracleComp.runWith_sample_bind]
    exact congrArg _ (funext fun x => ih x i used hu)
  | query_bind q cont ih =>
    rw [translate_query,ProbOracleComp.runWith_bind,PMF.map_bind,ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query]
    by_cases hi : i < Q
    · cases hp : pair p q with
      | none => simpa [action,oracle,hi,hp] using ih [] (i+1) used (fun h => hu (by omega))
      | some xy =>
        by_cases hj : i = j
        · subst i
          have he : used = false := hu le_rfl
          subst used
          have hbit : decide (cut j b ≤ j) = b := by cases b <;> simp [cut]
          simp only [action,oracle,hi,if_pos,hp,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,
            once,Bool.false_eq_true,ite_false,PMF.bind_map,PMF.map_comp,Function.comp_def,hbit]
          exact congrArg _ (funext fun y => ih y (j+1) true (by omega))
        · have hbit : decide (cut j b ≤ i) = decide (j ≤ i) := by
            cases b <;> simp [cut];omega
          simp only [action,oracle,hi,if_pos,hp,if_neg hj,ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_sample,draw_law,PMF.bind_map,PMF.map_comp,Function.comp_def,hbit]
          exact congrArg _ (funext fun y => ih y (i+1) used (fun h => hu (by omega)))
    · simpa [action,oracle,hi] using ih [] i used hu

noncomputable def program (p : Cipher.Params) (I : Impl Cipher.sig) (Q j : ℕ) (A : Machine 1) :=
  translate p I Q j (A.machine.runOracle A.time (Cipher.paramsWord p)) 0

noncomputable def experiment (p : Cipher.Params) (I : Impl Cipher.sig) (Q j : ℕ) (A : Machine 1) (b : Bool) :=
  (uniformWord p.keyLen).bind fun k =>
    (ProbOracleComp.runWith (Cipher.ssOracle p I b k) (program p I Q j A) false).map Prod.fst

theorem adjacent (p : Cipher.Params) (I : Impl Cipher.sig) (Q j : ℕ) (A : Machine 1) (b : Bool) :
    experiment p I Q j A b = game p I Q (cut j b) A := by
  rw [experiment,← PMF.map_bind,resample]
  exact simulate _ _ _ _ _ _ _ _ (fun _ => rfl)

end Foundations.MultiKeyChallenge
