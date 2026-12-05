import Definitions.Def_Foundations_LinearSigma_Bounds
import Definitions.Def_Foundations_LinearSigma_LayoutsRespond

/-! # Compiled respond pipeline -/
namespace Foundations.LinearSigma.Generic
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog Foundations.CSM
open TDFExchange (router cap routeK)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {q n t : ℕ} [Fact q.Prime] {V Y : Type} [AddCommGroup V] [Module (ZMod q) V] [Nonempty Y]
variable {M : Model q (Vec q n) V Y} {p : SigmaProtocol.Params} (K : Arithmetic M t p)

noncomputable def respondStage2 := router (respondLayout2 (room K)).block
def respondStage2Result (z : Word) : Word := encodeTuple [z]
theorem respondStage2_run (z : Word) (h_z : z.length ≤ room K) :
    (respondStage2 K).run (encodeTuple [z]) = PMF.pure (respondStage2Result z) :=
  respondLayout2_run _ z h_z
theorem respondStage2_cost : (respondStage2 K).cost ≤ factor K ^ 1 := by simpa only [pow_one,respondStage2] using final_cost K _ (respondLayout2_weight _)
theorem respondStage2_det : (respondStage2 K).Deterministic := det_router _

noncomputable def respondStage1 := stage (room K) (respondLayout1 (room K)) (K.component .addX) (respondStage2 K)
noncomputable def respondStage1Result (v r : Word) : Word := respondStage2Result (operation M t K.scalar .addX [r,v]) 
theorem respondStage1_run (v r : Word) (h_v : v.length ≤ room K) (h_r : r.length ≤ room K) :
    (respondStage1 K).run (encodeTuple [v,r]) = PMF.pure (respondStage1Result K v r) := by
  have hr := respondLayout1_run (room K) v r h_v h_r
  have hl : (encodeTuple [encodeTuple [r,v]]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .addX [r,v] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl|rfl) <;> assumption)
  rw [respondStage1,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact respondStage2_run K _  (op_room K _ _) 
theorem respondStage1_cost : (respondStage1 K).cost ≤ factor K ^ 2 :=
  chain_cost K _ _ _ (respondLayout1_weight _) ((le_ops K .addX).trans (Nat.le_add_right ..)) (respondStage2_cost K)
theorem respondStage1_det : (respondStage1 K).Deterministic := det_stage _ _ _ _ (K.det .addX) (respondStage2_det K)

noncomputable def respondStage0 := stage (room K) (respondLayout0 (room K)) (K.component .scaleX) (respondStage1 K)
noncomputable def respondStage0Result (pw x y r c : Word) : Word := respondStage1Result K (operation M t K.scalar .scaleX [c,x]) r
theorem respondStage0_run (pw x y r c : Word) (h_pw : pw.length ≤ room K) (h_x : x.length ≤ room K) (h_y : y.length ≤ room K) (h_r : r.length ≤ room K) (h_c : c.length ≤ room K) :
    (respondStage0 K).run (encodeTuple [pw,x,y,r,c]) = PMF.pure (respondStage0Result K pw x y r c) := by
  have hr := respondLayout0_run (room K) pw x y r c h_pw h_x h_y h_r h_c
  have hl : (encodeTuple [encodeTuple [c,x],r]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .scaleX [c,x] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl|rfl) <;> assumption)
  rw [respondStage0,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact respondStage1_run K _ r (op_room K _ _) h_r
theorem respondStage0_cost : (respondStage0 K).cost ≤ factor K ^ 3 :=
  chain_cost K _ _ _ (respondLayout0_weight _) ((le_ops K .scaleX).trans (Nat.le_add_right ..)) (respondStage1_cost K)
theorem respondStage0_det : (respondStage0 K).Deterministic := det_stage _ _ _ _ (K.det .scaleX) (respondStage1_det K)

end Foundations.LinearSigma.Generic
