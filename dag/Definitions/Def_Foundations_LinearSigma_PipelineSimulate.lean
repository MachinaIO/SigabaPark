import Definitions.Def_Foundations_LinearSigma_Bounds
import Definitions.Def_Foundations_LinearSigma_LayoutsSimulate

/-! # Compiled simulate pipeline -/
namespace Foundations.LinearSigma.Generic
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog Foundations.CSM
open TDFExchange (router cap routeK)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {q n t : ℕ} [Fact q.Prime] {V Y : Type} [AddCommGroup V] [Module (ZMod q) V] [Nonempty Y]
variable {M : Model q (Vec q n) V Y} {p : SigmaProtocol.Params} (K : Arithmetic M t p)

noncomputable def simulateStage6 := router (simulateLayout6 (room K)).block
def simulateStage6Result (b r : Word) : Word := encodeTuple [b,r]
theorem simulateStage6_run (b r : Word) (h_b : b.length ≤ room K) (h_r : r.length ≤ room K) :
    (simulateStage6 K).run (encodeTuple [b,r]) = PMF.pure (simulateStage6Result b r) :=
  simulateLayout6_run _ b r h_b h_r
theorem simulateStage6_cost : (simulateStage6 K).cost ≤ factor K ^ 1 := by simpa only [pow_one,simulateStage6] using final_cost K _ (simulateLayout6_weight _)
theorem simulateStage6_det : (simulateStage6 K).Deterministic := det_router _

noncomputable def simulateStage5 := stage (room K) (simulateLayout5 (room K)) (K.component .subV) (simulateStage6 K)
noncomputable def simulateStage5Result (w l r : Word) : Word := simulateStage6Result (operation M t K.scalar .subV [l,w]) r
theorem simulateStage5_run (w l r : Word) (h_w : w.length ≤ room K) (h_l : l.length ≤ room K) (h_r : r.length ≤ room K) :
    (simulateStage5 K).run (encodeTuple [w,l,r]) = PMF.pure (simulateStage5Result K w l r) := by
  have hr := simulateLayout5_run (room K) w l r h_w h_l h_r
  have hl : (encodeTuple [encodeTuple [l,w],r]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .subV [l,w] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl|rfl) <;> assumption)
  rw [simulateStage5,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact simulateStage6_run K _ r (op_room K _ _) h_r
theorem simulateStage5_cost : (simulateStage5 K).cost ≤ factor K ^ 2 :=
  chain_cost K _ _ _ (simulateLayout5_weight _) ((le_ops K .subV).trans (Nat.le_add_right ..)) (simulateStage6_cost K)

noncomputable def simulateStage4 := stage (room K) (simulateLayout4 (room K)) (K.component .scaleV) (simulateStage5 K)
noncomputable def simulateStage4Result (v l r c : Word) : Word := simulateStage5Result K (operation M t K.scalar .scaleV [c,v]) l r
theorem simulateStage4_run (v l r c : Word) (h_v : v.length ≤ room K) (h_l : l.length ≤ room K) (h_r : r.length ≤ room K) (h_c : c.length ≤ room K) :
    (simulateStage4 K).run (encodeTuple [v,l,r,c]) = PMF.pure (simulateStage4Result K v l r c) := by
  have hr := simulateLayout4_run (room K) v l r c h_v h_l h_r h_c
  have hl : (encodeTuple [encodeTuple [c,v],l,r]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .scaleV [c,v] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl|rfl) <;> assumption)
  rw [simulateStage4,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact simulateStage5_run K _ l r (op_room K _ _) h_l h_r
theorem simulateStage4_cost : (simulateStage4 K).cost ≤ factor K ^ 3 :=
  chain_cost K _ _ _ (simulateLayout4_weight _) ((le_ops K .scaleV).trans (Nat.le_add_right ..)) (simulateStage5_cost K)

noncomputable def simulateStage3 := stage (room K) (simulateLayout3 (room K)) (K.component .target) (simulateStage4 K)
noncomputable def simulateStage3Result (l r y c : Word) : Word := simulateStage4Result K (operation M t K.scalar .target [y]) l r c
theorem simulateStage3_run (l r y c : Word) (h_l : l.length ≤ room K) (h_r : r.length ≤ room K) (h_y : y.length ≤ room K) (h_c : c.length ≤ room K) :
    (simulateStage3 K).run (encodeTuple [l,r,y,c]) = PMF.pure (simulateStage3Result K l r y c) := by
  have hr := simulateLayout3_run (room K) l r y c h_l h_r h_y h_c
  have hl : (encodeTuple [encodeTuple [y],l,r,c]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .target [y] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl) <;> assumption)
  rw [simulateStage3,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact simulateStage4_run K _ l r c (op_room K _ _) h_l h_r h_c
theorem simulateStage3_cost : (simulateStage3 K).cost ≤ factor K ^ 4 :=
  chain_cost K _ _ _ (simulateLayout3_weight _) ((le_ops K .target).trans (Nat.le_add_right ..)) (simulateStage4_cost K)

noncomputable def simulateStage2 := stage (room K) (simulateLayout2 (room K)) (K.component .linear) (simulateStage3 K)
noncomputable def simulateStage2Result (r y c : Word) : Word := simulateStage3Result K (operation M t K.scalar .linear [y,r]) r y c
theorem simulateStage2_run (r y c : Word) (h_r : r.length ≤ room K) (h_y : y.length ≤ room K) (h_c : c.length ≤ room K) :
    (simulateStage2 K).run (encodeTuple [r,y,c]) = PMF.pure (simulateStage2Result K r y c) := by
  have hr := simulateLayout2_run (room K) r y c h_r h_y h_c
  have hl : (encodeTuple [encodeTuple [y,r],r,y,c]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .linear [y,r] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl|rfl) <;> assumption)
  rw [simulateStage2,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact simulateStage3_run K _ r y c (op_room K _ _) h_r h_y h_c
theorem simulateStage2_cost : (simulateStage2 K).cost ≤ factor K ^ 5 :=
  chain_cost K _ _ _ (simulateLayout2_weight _) ((le_ops K .linear).trans (Nat.le_add_right ..)) (simulateStage3_cost K)

noncomputable def simulateStage1 := stage (room K) (simulateLayout1 (room K)) (K.component .unpack) (simulateStage2 K)
noncomputable def simulateStage1Result (coins y c : Word) : Word := simulateStage2Result K (operation M t K.scalar .unpack [coins]) y c
theorem simulateStage1_run (coins y c : Word) (h_coins : coins.length ≤ room K) (h_y : y.length ≤ room K) (h_c : c.length ≤ room K) :
    (simulateStage1 K).run (encodeTuple [coins,y,c]) = PMF.pure (simulateStage1Result K coins y c) := by
  have hr := simulateLayout1_run (room K) coins y c h_coins h_y h_c
  have hl : (encodeTuple [encodeTuple [coins],y,c]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .unpack [coins] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl) <;> assumption)
  rw [simulateStage1,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact simulateStage2_run K _ y c (op_room K _ _) h_y h_c
theorem simulateStage1_cost : (simulateStage1 K).cost ≤ factor K ^ 6 :=
  chain_cost K _ _ _ (simulateLayout1_weight _) ((le_ops K .unpack).trans (Nat.le_add_right ..)) (simulateStage2_cost K)

noncomputable def simulateStage0 := stage (room K) (simulateLayout0 (room K)) (bits (t*n)) (simulateStage1 K)
theorem simulateStage0_run (pw y c : Word) (h_pw : pw.length ≤ room K) (h_y : y.length ≤ room K) (h_c : c.length ≤ room K) :
    (simulateStage0 K).run (encodeTuple [pw,y,c]) = (BitString.uniformList (t*n)).map (fun coins => simulateStage1Result K coins y c) := by
  have hr := simulateLayout0_run (room K) pw y c h_pw h_y h_c
  have hl : (encodeTuple [encodeTuple [],y,c]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  rw [← PMF.bind_pure_comp]
  apply stage_run _ _ _ _ _ (encodeTuple []) _ _ _ hr (bits_run ..) hl
  intro coins hv
  have hbits := BitString.length_of_mem_support_uniformList hv
  exact simulateStage1_run K coins y c (by unfold room base; omega) h_y h_c
theorem simulateStage0_cost : (simulateStage0 K).cost ≤ factor K ^ 7 :=
  chain_cost K _ _ _ (simulateLayout0_weight _) ((bits_cost _).trans (Nat.le_add_left ..)) (simulateStage1_cost K)

end Foundations.LinearSigma.Generic
