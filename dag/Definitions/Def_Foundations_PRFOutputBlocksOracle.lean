import Definitions.Def_Foundations_PRFOutputBlocks

/-! # Fixed-schedule PRF-to-PRG experiment
Boneh–Shoup Theorem 4.8. The oracle program queries precisely the listed
points, concatenates their replies, and passes the resulting generator
challenge to an arbitrary explicit decision machine. The two branches below
are equalities of complete output laws. -/
namespace Foundations.PRFOutputBlocks
open SigabaNeo Cslib

def queries : List Word → ProbOracleComp (fun _ : Fin 1 × Word => Word) Word
  | [] => pure []
  | x::xs => ProbOracleComp.query (spec := fun _ : Fin 1 × Word => Word) (0,x) >>= fun w =>
    (w ++ ·) <$> queries xs

theorem queries_run (p : PRF.Params) (g : Word → PMF Word) (xs : List Word) :
    ProbOracleComp.runWith (PRF.evalOracle p.inLen g) (queries xs) () =
      (collect p g xs).map fun r => (r,()) := by
  induction xs with
  | nil => simp [queries,collect,PMF.pure_map]
  | cons x xs ih =>
    simp only [queries,collect,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
      PMF.map_bind,PMF.bind_map,Function.comp_apply]
    congr 1
    funext z
    obtain ⟨w,⟨⟩⟩ := z
    simp [ProbOracleComp.runWith_map,ih,PMF.map_comp,Function.comp_def]

def params (s : ℕ) (p : PRF.Params) (t : ℕ) : PRG.Params :=
  {secBits := s, seedLen := p.keyLen, outLen := t*p.outLen}

noncomputable def generated (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ)
    (e : Fin t ↪ (Fin p.inLen → Bool)) : PMF Word :=
  (uniformWord p.keyLen).bind fun k =>
    (collect p (PRF.eval p I k) (points e)).map (PRG.challengeWord (params s p t))

noncomputable def oracleView (s : ℕ) (p : PRF.Params) (t : ℕ) (e : Fin t ↪ (Fin p.inLen → Bool))
    (A : Machine) (law : PMF (Word → PMF Word)) : PMF Word :=
  law.bind fun g =>
    (ProbOracleComp.runWith (PRF.evalOracle p.inLen g) (queries (points e)) ()).bind fun z =>
      A.run (PRG.challengeWord (params s p t) z.1)

theorem exact_views (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ)
    (e : Fin t ↪ (Fin p.inLen → Bool)) (A : Machine) :
    oracleView s p t e A (PRF.realFun p I) = (generated s p I t e).bind A.run ∧
    oracleView s p t e A (PRF.idealFun p) = (PRG.idealInstance (params s p t)).bind A.run := by
  constructor
  · simp [oracleView,PRF.realFun,generated,queries_run,PMF.bind_map,PMF.bind_bind,Function.comp_def]
  · simp only [oracleView,queries_run,PMF.bind_map,Function.comp_def]
    rw [← PMF.bind_bind,ideal_uniform]
    simp [PRG.idealInstance,params,PMF.bind_map,Function.comp_def]

end Foundations.PRFOutputBlocks
