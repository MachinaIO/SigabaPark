import Definitions.Def_Foundations_AKERegistrationGame
import Definitions.Def_Foundations_AKEOneNonce

/-! # State projections for adaptive real and effective-key AKE experiments
A private challenger state may carry auxiliary certificates, randomness or a
signing journal. If each reachable query projects to the same protocol event,
and the public log, exposure and clock agree, projection preserves the adversary's
output and effective-key records through the entire clocked execution.
-/
namespace Foundations.AKEGameProjection
open SigabaNeo Cslib AKEPartner AKEExperiment

def records {S U : Type} (f : S → U) (st : S × List Record) := (f st.1,st.2)

theorem call {S U : Type} (d : Driver S) (e : Driver U) (f : S → U) (pf : Partner)
    (K : PMF W) (m : Mode) (ideal : Bool) (q : Fin 7 × W) (s : S) (rs : List Record)
    (law : (d.step q s).map (fun r => (r.1,f r.2))=e.step q (f s))
    (visible : ∀ u, d.publicLog u=e.publicLog (f u) ∧
      d.exposure u=e.exposure (f u) ∧ d.clock u=e.clock (f u)) :
    (deliver d pf K m ideal q (s,rs)).map (fun r => (r.1, records f r.2))=
      deliver e pf K m ideal q (f s,rs) := by
  unfold deliver
  rw [←law,PMF.bind_map,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro r _
  obtain ⟨hl,he,hc⟩ := visible r.2
  simp only [Function.comp_def]
  cases h : r.1.finished with
  | none => simp [records]
  | some i =>
    cases ideal <;> simp [records,hl,he,hc,PMF.map_bind,PMF.map_comp,Function.comp_def]

theorem whole {S U : Type} (d : Driver S) (e : Driver U) (f : S → U) (pf : Partner)
    (K : PMF W) (m : Mode) (ideal : Bool) (A : Machine 7) (w : W) (s : S) (rs : List Record)
    (law : ∀ q : Fin 7 × W, q.2.length≤A.time → ∀ u, (d.step q u).map (fun r => (r.1,f r.2))=e.step q (f u))
    (visible : ∀ u, d.publicLog u=e.publicLog (f u) ∧
      d.exposure u=e.exposure (f u) ∧ d.clock u=e.clock (f u)) :
    (A.runWith (deliver d pf K m ideal) w (s,rs)).map (fun r => (r.1,records f r.2))=
      A.runWith (deliver e pf K m ideal) w (f s,rs) := by
  let stop {V : Type} (O : Fin 7 × W → StateT V PMF W) := fun (q : Fin 7 × W) (v : V) =>
    if q.2.length≤A.time then O q v else PMF.pure ([],v)
  have same {V : Type} (O : Fin 7 × W → StateT V PMF W) (v : V) :
      A.runWith O w v=A.runWith (stop O) w v :=
    FDHNativeRelay.agree_calls A w O (stop O) (fun q h => funext fun u => by simp [stop,h]) v
  rw [same (deliver d pf K m ideal),same (deliver e pf K m ideal)]
  symm
  apply Relay.runWith_stateMap _ _ (records f) _ (A.machine.runOracle A.time w) (s,rs)
  intro q st
  by_cases h : q.2.length≤A.time
  · simp only [stop,h,ite_true]
    exact (call d e f pf K m ideal q st.1 st.2 (law q h st.1) visible).symm
  · simp [stop,h]

end Foundations.AKEGameProjection
