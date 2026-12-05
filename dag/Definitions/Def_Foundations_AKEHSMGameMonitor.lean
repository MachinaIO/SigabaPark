import Definitions.Def_Foundations_AKEHSMDriver

/-! # Ciphertext prequery bound in the full AKE3 and AKE4 experiments
The monitor follows the actual users, compromises, arbitrary HSM inputs,
encrypted authenticators and effective-key computations. Each registered HSM
call contributes at most one prediction and each responder encryption adds
its ciphertext. Removing the monitor preserves the full execution law.
-/
namespace Foundations.AKEHSMGameMonitor
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEHSMInstruction AKEHSMExchange
open AKEHSMDriver
abbrev Base := Host × List Record

noncomputable def after (g : Config) (v : Protocol) (error : W) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : Base) (r : Event × Host) :=
  deliver {driver g v error with step:=fun _ _ => PMF.pure r} pf (uniformWord g.keyLen) hsm ideal q s

noncomputable def instructions (g : Config) (v : Protocol) (error : W) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : Base) :=
  (plan g v error q s.1).map (follow (after g v error pf ideal q s))

theorem execution (g : Config) (v : Protocol) (error : W) (pf : Partner) (ideal : Bool) (q : Fin 7 × W) (s : Base) :
    (instructions g v error pf ideal q s).bind (eval g.e g.E)=
      deliver (driver g v error) pf (uniformWord g.keyLen) hsm ideal q s := by
  simp only [instructions,PMF.bind_map,Function.comp_def,seq,after,deliver,driver,step,PMF.bind_bind,PMF.pure_bind]
  apply Probability.PMF.bind_congr_on_support;intro u _
  apply Probability.PMF.bind_congr_on_support;intro r _
  simp [after,deliver,driver]

noncomputable def call (g : Config) (v : Protocol) (error : W) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : Base × Log) :=
  (instructions g v error pf ideal q s.1).bind fun u =>
    (watched g.e g.E (hidden v) error s.2 u).map fun r => (r.1.1,r.1.2,r.2)

theorem game (g : Config) (v : Protocol) (error : W) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (s : Base) :
    A.runWith (deliver (driver g v error) pf (uniformWord g.keyLen) hsm ideal) input s=
      (A.runWith (call g v error pf ideal) input (s,{})).map (fun r => (r.1,r.2.1)) := by
  apply Relay.runWith_stateMap (call g v error pf ideal) (deliver (driver g v error) pf (uniformWord g.keyLen) hsm ideal) Prod.fst _ (A.machine.runOracle A.time input) ((s,{}) : Base × Log)
  intro q t
  rw [←execution,call,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro u _
  rw [PMF.map_comp,←erase g.e g.E (hidden v) error t.2 u]
  rfl

theorem prequery (g : Config) (v : Protocol) (error : W) (pf : Partner) (ideal : Bool)
    (A : Machine 7) (input : W) (s : Base) (ε : ENNReal) (strong : AKEHSMPrequery.Strong g.e g.E error ε) :
    (A.runWith (call g v error pf ideal) input (s,{})).toOuterMeasure {r | r.2.2.bad=true} ≤
      (A.time.choose 2 : ℕ)*ε := by
  let O := call g v error pf ideal
  let start : Base × Log := ((s,{}) : Base × Log)
  suffices h : (A.runWith O input start).toOuterMeasure {r | r.2.2.bad=true} ≤
      ((A.time*start.2.seen.card+A.time.choose 2 : ℕ):ENNReal)*ε by simpa [start,O] using h
  apply ProbOracleComp.toOuterMeasure_bad_choose_two_le (handler:=O) (bad:=fun z => z.2.bad=true)
    (fun z => z.2.seen.card) ε _ _ (A.machine.query_bounds_runOracle A.time input).1 (s:=start) (by simp [start])
  · intro q t clean
    simp only [O,call,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_map_apply]
    let D := instructions g v error pf ideal q t.1
    calc
      _ ≤ ∑' u,D u*(t.2.seen.card*ε) := by
        apply tsum_le_tsum
        intro u
        exact mul_le_mul_right (risk g.e g.E _ error ε strong t.2 (by simpa using clean) u) _
      _ = _ := by rw [ENNReal.tsum_mul_right,D.tsum_coe,one_mul]
  · intro q t _ r hr _
    simp only [O,call,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hr
    obtain ⟨u,_,z,hz,rfl⟩ := hr
    exact growth g.e g.E _ _ _ u z hz

end Foundations.AKEHSMGameMonitor
