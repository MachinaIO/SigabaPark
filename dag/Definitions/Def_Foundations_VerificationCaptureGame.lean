import Definitions.Def_Foundations_VerificationCapture
import Definitions.Def_Foundations_VerificationQueryBound

/-! # Verification selector as a stateful game on the original native adversary
The original machine runs to its own clock. Once a slot is captured the game
suppresses every later signing call and retains the original signing history. -/
namespace Foundations.VerificationCaptureGame
open SigabaNeo Cslib VerificationReplay VerificationCapture
open VerificationSelector (selectQuery fresh)
abbrev St := W × Signed

noncomputable def route (p : MAC.Params) (I : Impl MAC.sig) (k : W) (q : Q) (s : Signed) (next : W) :
    PMF (W × St) :=
  if SigabaNeo.Tape.hd next then PMF.pure ([],next,s)
  else if q.1=MAC.signOp then (MAC.signOracle p I k (0,q.2) s).map (fun z => (z.1,next,z.2))
  else PMF.pure (if fresh p q.2 s then encBit false else [],next,s)
noncomputable def oracle (p : MAC.Params) (I : Impl MAC.sig) (k : W) (q : Q) (st : St) :=
  let C := max st.1.length q.2.length
  ((VerificationCapture.machine C).run (encodeTuple [st.1,[decide (q.1=MAC.signOp)],q.2])).bind
    (route p I k q st.2)
def result (z : W × St) : W × Signed :=
  (if SigabaNeo.Tape.hd z.2.1 then z.2.1.tail else [],z.2.2)
noncomputable def run (p : MAC.Params) (I : Impl MAC.sig) (k : W) (a : Pgm) (v : Cursor) (s : Signed) :=
  (ProbOracleComp.runWith (oracle p I k) a (wire v,s)).map result

theorem next (p : MAC.Params) (I : Impl MAC.sig) (k : W) (q : Q) (v : Cursor) (s : Signed) :
    oracle p I k q (wire v,s)=route p I k q s (wire (VerificationCapture.step v (decide (q.1=MAC.signOp)) q.2)) := by
  rw [oracle,(VerificationCapture.law _ v _ _ (le_max_left ..) (le_max_right ..)).2,PMF.pure_bind]

theorem frozen (p : MAC.Params) (I : Impl MAC.sig) (k : W) (a : Pgm) (v : W) (s : Signed) :
    run p I k a (.closed v) s=PMF.pure (v,s) := by
  induction a using ProbOracleComp.induction with
  | pure => simp [run,ProbOracleComp.runWith_pure,result,wire,SigabaNeo.Tape.hd]
  | sample_bind n c ih =>
    unfold run at *
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind,ih,PMF.bind_const]
  | query_bind q c ih =>
    unfold run at *
    rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,next]
    simp only [VerificationCapture.step,
      route,wire,SigabaNeo.Tape.hd,List.headD_cons,ite_true,PMF.pure_bind]
    exact ih []

theorem selector (p : MAC.Params) (I : Impl MAC.sig) (k : W) (a : Pgm) (i : ℕ) (s : Signed) :
    run p I k a (.live i) s=ProbOracleComp.runWith (MAC.signOracle p I k) (selectQuery p a s i) s := by
  induction a using ProbOracleComp.induction generalizing s i with
  | pure z =>
    change _=ProbOracleComp.runWith _ (.pure []) s
    simp [run,result,wire,SigabaNeo.Tape.hd,ProbOracleComp.runWith_pure]
  | sample_bind n c ih =>
    unfold run at *
    change _=ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= fun j => selectQuery p (c j) s i) s
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind,ih]
  | query_bind q c ih =>
    unfold run
    rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,next,PMF.map_bind]
    change _=ProbOracleComp.runWith _ (selectQuery p (.liftBind (.inr q) c) s i) s
    cases i with
    | zero =>
      simp only [VerificationCapture.step,route,wire,SigabaNeo.Tape.hd,List.headD_cons,ite_true,PMF.pure_bind]
      change run p I k (c []) (.closed _) s=_
      rw [frozen]
      by_cases hs : q.1=MAC.signOp <;> simp [selectQuery,hs,ProbOracleComp.runWith_pure]
    | succ i =>
      by_cases hs : q.1=MAC.signOp
      · by_cases hm : MAC.IsMsg p q.2
        · simp only [VerificationCapture.step,route,wire,SigabaNeo.Tape.hd,List.headD_cons,Bool.false_eq_true,ite_false,hs,ite_true,
            MAC.signOracle,hm,PMF.bind_map,Function.comp_def]
          change _=ProbOracleComp.runWith _ (selectQuery p (.liftBind (.inr q) c) s (i+1)) s
          rw [selectQuery,if_pos hs,if_pos hm]
          change _=((MAC.signOracle p I k (0,q.2) s).bind _)
          simp only [MAC.signOracle,hm,ite_true,PMF.bind_map,Function.comp_def]
          exact congrArg (PMF.bind _) (funext fun t => ih t i (s++[(q.2,t)]))
        · simp only [VerificationCapture.step,route,wire,SigabaNeo.Tape.hd,List.headD_cons,Bool.false_eq_true,ite_false,hs,ite_true,
            MAC.signOracle,hm,PMF.pure_map,PMF.pure_bind]
          simpa only [run,wire,selectQuery,hs,hm,ite_false,ite_true] using ih [] i s
      · simp only [VerificationCapture.step,route,wire,SigabaNeo.Tape.hd,List.headD_cons,Bool.false_eq_true,ite_false,hs,PMF.pure_bind]
        simpa only [run,wire,selectQuery,hs,ite_false] using ih (if fresh p q.2 s then encBit false else []) i s

theorem bound (p : MAC.Params) (I : Impl MAC.sig) (A : Machine 2) :
    MAC.vqExp p I A true ≤ ∑ i ∈ Finset.range A.time,
      ((uniformWord p.keyLen).bind fun k =>
        ((A.runWith (oracle p I k) (MAC.paramsWord p) (wire (.live i),[])).map result).bind fun z =>
          MAC.forgeryWins p I k z.2 z.1) true := by
  have h := (VerificationQueryBound.native_bound p I A).2
  simpa only [VerificationSelector.test,←selector,run,Machine.runWith] using h
end Foundations.VerificationCaptureGame
