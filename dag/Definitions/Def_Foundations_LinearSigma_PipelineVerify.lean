import Definitions.Def_Foundations_LinearSigma_Bounds
import Definitions.Def_Foundations_LinearSigma_LayoutsVerify

/-! # Compiled verify pipeline -/
namespace Foundations.LinearSigma.Generic
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog Foundations.CSM
open TDFExchange (router cap routeK)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {q n t : ℕ} [Fact q.Prime] {V Y : Type} [AddCommGroup V] [Module (ZMod q) V] [Nonempty Y]
variable {M : Model q (Vec q n) V Y} {p : SigmaProtocol.Params} (K : Arithmetic M t p)

noncomputable def verifyStage6 := router (verifyLayout6 (room K)).block
def verifyStage6Result (answer : Word) : Word := encodeTuple [answer]
theorem verifyStage6_run (answer : Word) (h_answer : answer.length ≤ room K) :
    (verifyStage6 K).run (encodeTuple [answer]) = PMF.pure (verifyStage6Result answer) :=
  verifyLayout6_run _ answer h_answer
theorem verifyStage6_cost : (verifyStage6 K).cost ≤ factor K ^ 1 := by simpa only [pow_one,verifyStage6] using final_cost K _ (verifyLayout6_weight _)
theorem verifyStage6_det : (verifyStage6 K).Deterministic := det_router _

noncomputable def verifyStage5 := stage (room K) (verifyLayout5 (room K)) (K.component .samePair) (verifyStage6 K)
noncomputable def verifyStage5Result (b zz u z : Word) : Word := verifyStage6Result (operation M t K.scalar .samePair [u,z,b,zz]) 
theorem verifyStage5_run (b zz u z : Word) (h_b : b.length ≤ room K) (h_zz : zz.length ≤ room K) (h_u : u.length ≤ room K) (h_z : z.length ≤ room K) :
    (verifyStage5 K).run (encodeTuple [b,zz,u,z]) = PMF.pure (verifyStage5Result K b zz u z) := by
  have hr := verifyLayout5_run (room K) b zz u z h_b h_zz h_u h_z
  have hl : (encodeTuple [encodeTuple [u,z,b,zz]]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .samePair [u,z,b,zz] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl|rfl|rfl|rfl) <;> assumption)
  rw [verifyStage5,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact verifyStage6_run K _  (op_room K _ _) 
theorem verifyStage5_cost : (verifyStage5 K).cost ≤ factor K ^ 2 :=
  chain_cost K _ _ _ (verifyLayout5_weight _) ((le_ops K .samePair).trans (Nat.le_add_right ..)) (verifyStage6_cost K)
theorem verifyStage5_det : (verifyStage5 K).Deterministic := det_stage _ _ _ _ (K.det .samePair) (verifyStage6_det K)

noncomputable def verifyStage4 := stage (room K) (verifyLayout4 (room K)) (K.component .subV) (verifyStage5 K)
noncomputable def verifyStage4Result (w l zz u z : Word) : Word := verifyStage5Result K (operation M t K.scalar .subV [l,w]) zz u z
theorem verifyStage4_run (w l zz u z : Word) (h_w : w.length ≤ room K) (h_l : l.length ≤ room K) (h_zz : zz.length ≤ room K) (h_u : u.length ≤ room K) (h_z : z.length ≤ room K) :
    (verifyStage4 K).run (encodeTuple [w,l,zz,u,z]) = PMF.pure (verifyStage4Result K w l zz u z) := by
  have hr := verifyLayout4_run (room K) w l zz u z h_w h_l h_zz h_u h_z
  have hl : (encodeTuple [encodeTuple [l,w],zz,u,z]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .subV [l,w] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl|rfl) <;> assumption)
  rw [verifyStage4,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact verifyStage5_run K _ zz u z (op_room K _ _) h_zz h_u h_z
theorem verifyStage4_cost : (verifyStage4 K).cost ≤ factor K ^ 3 :=
  chain_cost K _ _ _ (verifyLayout4_weight _) ((le_ops K .subV).trans (Nat.le_add_right ..)) (verifyStage5_cost K)
theorem verifyStage4_det : (verifyStage4 K).Deterministic := det_stage _ _ _ _ (K.det .subV) (verifyStage5_det K)

noncomputable def verifyStage3 := stage (room K) (verifyLayout3 (room K)) (K.component .scaleV) (verifyStage4 K)
noncomputable def verifyStage3Result (v l zz u c z : Word) : Word := verifyStage4Result K (operation M t K.scalar .scaleV [c,v]) l zz u z
theorem verifyStage3_run (v l zz u c z : Word) (h_v : v.length ≤ room K) (h_l : l.length ≤ room K) (h_zz : zz.length ≤ room K) (h_u : u.length ≤ room K) (h_c : c.length ≤ room K) (h_z : z.length ≤ room K) :
    (verifyStage3 K).run (encodeTuple [v,l,zz,u,c,z]) = PMF.pure (verifyStage3Result K v l zz u c z) := by
  have hr := verifyLayout3_run (room K) v l zz u c z h_v h_l h_zz h_u h_c h_z
  have hl : (encodeTuple [encodeTuple [c,v],l,zz,u,z]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .scaleV [c,v] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl|rfl) <;> assumption)
  rw [verifyStage3,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact verifyStage4_run K _ l zz u z (op_room K _ _) h_l h_zz h_u h_z
theorem verifyStage3_cost : (verifyStage3 K).cost ≤ factor K ^ 4 :=
  chain_cost K _ _ _ (verifyLayout3_weight _) ((le_ops K .scaleV).trans (Nat.le_add_right ..)) (verifyStage4_cost K)
theorem verifyStage3_det : (verifyStage3 K).Deterministic := det_stage _ _ _ _ (K.det .scaleV) (verifyStage4_det K)

noncomputable def verifyStage2 := stage (room K) (verifyLayout2 (room K)) (K.component .target) (verifyStage3 K)
noncomputable def verifyStage2Result (l zz y u c z : Word) : Word := verifyStage3Result K (operation M t K.scalar .target [y]) l zz u c z
theorem verifyStage2_run (l zz y u c z : Word) (h_l : l.length ≤ room K) (h_zz : zz.length ≤ room K) (h_y : y.length ≤ room K) (h_u : u.length ≤ room K) (h_c : c.length ≤ room K) (h_z : z.length ≤ room K) :
    (verifyStage2 K).run (encodeTuple [l,zz,y,u,c,z]) = PMF.pure (verifyStage2Result K l zz y u c z) := by
  have hr := verifyLayout2_run (room K) l zz y u c z h_l h_zz h_y h_u h_c h_z
  have hl : (encodeTuple [encodeTuple [y],l,zz,u,c,z]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .target [y] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl) <;> assumption)
  rw [verifyStage2,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact verifyStage3_run K _ l zz u c z (op_room K _ _) h_l h_zz h_u h_c h_z
theorem verifyStage2_cost : (verifyStage2 K).cost ≤ factor K ^ 5 :=
  chain_cost K _ _ _ (verifyLayout2_weight _) ((le_ops K .target).trans (Nat.le_add_right ..)) (verifyStage3_cost K)
theorem verifyStage2_det : (verifyStage2 K).Deterministic := det_stage _ _ _ _ (K.det .target) (verifyStage3_det K)

noncomputable def verifyStage1 := stage (room K) (verifyLayout1 (room K)) (K.component .linear) (verifyStage2 K)
noncomputable def verifyStage1Result (zz y u c z : Word) : Word := verifyStage2Result K (operation M t K.scalar .linear [y,z]) zz y u c z
theorem verifyStage1_run (zz y u c z : Word) (h_zz : zz.length ≤ room K) (h_y : y.length ≤ room K) (h_u : u.length ≤ room K) (h_c : c.length ≤ room K) (h_z : z.length ≤ room K) :
    (verifyStage1 K).run (encodeTuple [zz,y,u,c,z]) = PMF.pure (verifyStage1Result K zz y u c z) := by
  have hr := verifyLayout1_run (room K) zz y u c z h_zz h_y h_u h_c h_z
  have hl : (encodeTuple [encodeTuple [y,z],zz,y,u,c,z]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .linear [y,z] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl|rfl) <;> assumption)
  rw [verifyStage1,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact verifyStage2_run K _ zz y u c z (op_room K _ _) h_zz h_y h_u h_c h_z
theorem verifyStage1_cost : (verifyStage1 K).cost ≤ factor K ^ 6 :=
  chain_cost K _ _ _ (verifyLayout1_weight _) ((le_ops K .linear).trans (Nat.le_add_right ..)) (verifyStage2_cost K)
theorem verifyStage1_det : (verifyStage1 K).Deterministic := det_stage _ _ _ _ (K.det .linear) (verifyStage2_det K)

noncomputable def verifyStage0 := stage (room K) (verifyLayout0 (room K)) (K.component .norm) (verifyStage1 K)
noncomputable def verifyStage0Result (pw y u c z : Word) : Word := verifyStage1Result K (operation M t K.scalar .norm [z]) y u c z
theorem verifyStage0_run (pw y u c z : Word) (h_pw : pw.length ≤ room K) (h_y : y.length ≤ room K) (h_u : u.length ≤ room K) (h_c : c.length ≤ room K) (h_z : z.length ≤ room K) :
    (verifyStage0 K).run (encodeTuple [pw,y,u,c,z]) = PMF.pure (verifyStage0Result K pw y u c z) := by
  have hr := verifyLayout0_run (room K) pw y u c z h_pw h_y h_u h_c h_z
  have hl : (encodeTuple [encodeTuple [z],y,u,c,z]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .norm [z] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl) <;> assumption)
  rw [verifyStage0,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact verifyStage1_run K _ y u c z (op_room K _ _) h_y h_u h_c h_z
theorem verifyStage0_cost : (verifyStage0 K).cost ≤ factor K ^ 7 :=
  chain_cost K _ _ _ (verifyLayout0_weight _) ((le_ops K .norm).trans (Nat.le_add_right ..)) (verifyStage1_cost K)
theorem verifyStage0_det : (verifyStage0 K).Deterministic := det_stage _ _ _ _ (K.det .norm) (verifyStage1_det K)

end Foundations.LinearSigma.Generic
