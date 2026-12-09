import Definitions.Def_Foundations_LinearSigma_Bounds
import Definitions.Def_Foundations_LinearSigma_LayoutsExtract

/-! # Compiled extract pipeline -/
namespace Foundations.LinearSigma.Generic
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog Foundations.CSM
open TDFExchange (router cap routeK)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {q n t : ℕ} [Fact q.Prime] {V Y : Type} [AddCommGroup V] [Module (ZMod q) V] [Nonempty Y]
variable {M : Model q (Vec q n) V Y} {p : SigmaProtocol.Params} (K : Arithmetic M t p)

noncomputable def extractStage4 := router (extractLayout4 (room K)).block
def extractStage4Result (out : Word) : Word := encodeTuple [out]
theorem extractStage4_run (out : Word) (h_out : out.length ≤ room K) :
    (extractStage4 K).run (encodeTuple [out]) = PMF.pure (extractStage4Result out) :=
  extractLayout4_run _ out h_out
theorem extractStage4_cost : (extractStage4 K).cost ≤ factor K ^ 1 := by simpa only [pow_one,extractStage4] using final_cost K _ (extractLayout4_weight _)
theorem extractStage4_det : (extractStage4 K).Deterministic := det_router _

noncomputable def extractStage3 := stage (room K) (extractLayout3 (room K)) (K.component .scaleX) (extractStage4 K)
noncomputable def extractStage3Result (dx j : Word) : Word := extractStage4Result (operation M t K.scalar .scaleX [j,dx]) 
theorem extractStage3_run (dx j : Word) (h_dx : dx.length ≤ room K) (h_j : j.length ≤ room K) :
    (extractStage3 K).run (encodeTuple [dx,j]) = PMF.pure (extractStage3Result K dx j) := by
  have hr := extractLayout3_run (room K) dx j h_dx h_j
  have hl : (encodeTuple [encodeTuple [j,dx]]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .scaleX [j,dx] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl|rfl) <;> assumption)
  rw [extractStage3,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact extractStage4_run K _  (op_room K _ _) 
theorem extractStage3_cost : (extractStage3 K).cost ≤ factor K ^ 2 :=
  chain_cost K _ _ _ (extractLayout3_weight _) ((le_ops K .scaleX).trans (Nat.le_add_right ..)) (extractStage4_cost K)
theorem extractStage3_det : (extractStage3 K).Deterministic := det_stage _ _ _ _ (K.det .scaleX) (extractStage4_det K)

noncomputable def extractStage2 := stage (room K) (extractLayout2 (room K)) (K.component .subX) (extractStage3 K)
noncomputable def extractStage2Result (j z s : Word) : Word := extractStage3Result K (operation M t K.scalar .subX [z,s]) j
theorem extractStage2_run (j z s : Word) (h_j : j.length ≤ room K) (h_z : z.length ≤ room K) (h_s : s.length ≤ room K) :
    (extractStage2 K).run (encodeTuple [j,z,s]) = PMF.pure (extractStage2Result K j z s) := by
  have hr := extractLayout2_run (room K) j z s h_j h_z h_s
  have hl : (encodeTuple [encodeTuple [z,s],j]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .subX [z,s] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl|rfl) <;> assumption)
  rw [extractStage2,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact extractStage3_run K _ j (op_room K _ _) h_j
theorem extractStage2_cost : (extractStage2 K).cost ≤ factor K ^ 3 :=
  chain_cost K _ _ _ (extractLayout2_weight _) ((le_ops K .subX).trans (Nat.le_add_right ..)) (extractStage3_cost K)
theorem extractStage2_det : (extractStage2 K).Deterministic := det_stage _ _ _ _ (K.det .subX) (extractStage3_det K)

noncomputable def extractStage1 := stage (room K) (extractLayout1 (room K)) (K.component .invScalar) (extractStage2 K)
noncomputable def extractStage1Result (h z s : Word) : Word := extractStage2Result K (operation M t K.scalar .invScalar [h]) z s
theorem extractStage1_run (h z s : Word) (h_h : h.length ≤ room K) (h_z : z.length ≤ room K) (h_s : s.length ≤ room K) :
    (extractStage1 K).run (encodeTuple [h,z,s]) = PMF.pure (extractStage1Result K h z s) := by
  have hr := extractLayout1_run (room K) h z s h_h h_z h_s
  have hl : (encodeTuple [encodeTuple [h],z,s]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .invScalar [h] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl) <;> assumption)
  rw [extractStage1,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact extractStage2_run K _ z s (op_room K _ _) h_z h_s
theorem extractStage1_cost : (extractStage1 K).cost ≤ factor K ^ 4 :=
  chain_cost K _ _ _ (extractLayout1_weight _) ((le_ops K .invScalar).trans (Nat.le_add_right ..)) (extractStage2_cost K)
theorem extractStage1_det : (extractStage1 K).Deterministic := det_stage _ _ _ _ (K.det .invScalar) (extractStage2_det K)

noncomputable def extractStage0 := stage (room K) (extractLayout0 (room K)) (K.component .subScalar) (extractStage1 K)
noncomputable def extractStage0Result (pw y u c z d s : Word) : Word := extractStage1Result K (operation M t K.scalar .subScalar [c,d]) z s
theorem extractStage0_run (pw y u c z d s : Word) (h_pw : pw.length ≤ room K) (h_y : y.length ≤ room K) (h_u : u.length ≤ room K) (h_c : c.length ≤ room K) (h_z : z.length ≤ room K) (h_d : d.length ≤ room K) (h_s : s.length ≤ room K) :
    (extractStage0 K).run (encodeTuple [pw,y,u,c,z,d,s]) = PMF.pure (extractStage0Result K pw y u c z d s) := by
  have hr := extractLayout0_run (room K) pw y u c z d s h_pw h_y h_u h_c h_z h_d h_s
  have hl : (encodeTuple [encodeTuple [c,d],z,s]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .subScalar [c,d] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl|rfl) <;> assumption)
  rw [extractStage0,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact extractStage1_run K _ z s (op_room K _ _) h_z h_s
theorem extractStage0_cost : (extractStage0 K).cost ≤ factor K ^ 5 :=
  chain_cost K _ _ _ (extractLayout0_weight _) ((le_ops K .subScalar).trans (Nat.le_add_right ..)) (extractStage1_cost K)
theorem extractStage0_det : (extractStage0 K).Deterministic := det_stage _ _ _ _ (K.det .subScalar) (extractStage1_det K)

end Foundations.LinearSigma.Generic
