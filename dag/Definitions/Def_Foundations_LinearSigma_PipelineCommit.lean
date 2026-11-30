import Definitions.Def_Foundations_LinearSigma_Bounds
import Definitions.Def_Foundations_LinearSigma_LayoutsCommit

/-! # Compiled commit pipeline -/
namespace Foundations.LinearSigma.Generic
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog Foundations.CSM
open TDFExchange (router cap routeK)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {q n t : ℕ} [Fact q.Prime] {V Y : Type} [AddCommGroup V] [Module (ZMod q) V] [Nonempty Y]
variable {M : Model q (Vec q n) V Y} {p : SigmaProtocol.Params} (K : Arithmetic M t p)

noncomputable def commitStage3 := router (commitLayout3 (room K)).block
def commitStage3Result (b r : Word) : Word := encodeTuple [b,r]
theorem commitStage3_run (b r : Word) (h_b : b.length ≤ room K) (h_r : r.length ≤ room K) :
    (commitStage3 K).run (encodeTuple [b,r]) = PMF.pure (commitStage3Result b r) :=
  commitLayout3_run _ b r h_b h_r
theorem commitStage3_cost : (commitStage3 K).cost ≤ factor K ^ 1 := by simpa only [pow_one,commitStage3] using final_cost K _ (commitLayout3_weight _)
theorem commitStage3_det : (commitStage3 K).Deterministic := det_router _

noncomputable def commitStage2 := stage (room K) (commitLayout2 (room K)) (K.component .linear) (commitStage3 K)
noncomputable def commitStage2Result (r y : Word) : Word := commitStage3Result (operation M t K.scalar .linear [y,r]) r
theorem commitStage2_run (r y : Word) (h_r : r.length ≤ room K) (h_y : y.length ≤ room K) :
    (commitStage2 K).run (encodeTuple [r,y]) = PMF.pure (commitStage2Result K r y) := by
  have hr := commitLayout2_run (room K) r y h_r h_y
  have hl : (encodeTuple [encodeTuple [y,r],r]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .linear [y,r] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl|rfl) <;> assumption)
  rw [commitStage2,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact commitStage3_run K _ r (op_room K _ _) h_r
theorem commitStage2_cost : (commitStage2 K).cost ≤ factor K ^ 2 :=
  chain_cost K _ _ _ (commitLayout2_weight _) ((le_ops K .linear).trans (Nat.le_add_right ..)) (commitStage3_cost K)

noncomputable def commitStage1 := stage (room K) (commitLayout1 (room K)) (K.component .unpack) (commitStage2 K)
noncomputable def commitStage1Result (coins y : Word) : Word := commitStage2Result K (operation M t K.scalar .unpack [coins]) y
theorem commitStage1_run (coins y : Word) (h_coins : coins.length ≤ room K) (h_y : y.length ≤ room K) :
    (commitStage1 K).run (encodeTuple [coins,y]) = PMF.pure (commitStage1Result K coins y) := by
  have hr := commitLayout1_run (room K) coins y h_coins h_y
  have hl : (encodeTuple [encodeTuple [coins],y]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  have ha := K.law .unpack [coins] (by simp) (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro w (rfl) <;> assumption)
  rw [commitStage1,stage_point _ _ _ _ _ _ _ _ hr ha hl]
  exact commitStage2_run K _ y (op_room K _ _) h_y
theorem commitStage1_cost : (commitStage1 K).cost ≤ factor K ^ 3 :=
  chain_cost K _ _ _ (commitLayout1_weight _) ((le_ops K .unpack).trans (Nat.le_add_right ..)) (commitStage2_cost K)

noncomputable def commitStage0 := stage (room K) (commitLayout0 (room K)) (bits (t*n)) (commitStage1 K)
theorem commitStage0_run (pw x y : Word) (h_pw : pw.length ≤ room K) (h_x : x.length ≤ room K) (h_y : y.length ≤ room K) :
    (commitStage0 K).run (encodeTuple [pw,x,y]) = (BitString.uniformList (t*n)).map (fun coins => commitStage1Result K coins y) := by
  have hr := commitLayout0_run (room K) pw x y h_pw h_x h_y
  have hl : (encodeTuple [encodeTuple [],y]).length ≤ cap (room K) := by
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,cap]; omega
  rw [← PMF.bind_pure_comp]
  apply stage_run _ _ _ _ _ (encodeTuple []) _ _ _ hr (bits_run ..) hl
  intro coins hv
  have hbits := BitString.length_of_mem_support_uniformList hv
  exact commitStage1_run K coins y (by unfold room base; omega) h_y
theorem commitStage0_cost : (commitStage0 K).cost ≤ factor K ^ 4 :=
  chain_cost K _ _ _ (commitLayout0_weight _) ((bits_cost _).trans (Nat.le_add_left ..)) (commitStage1_cost K)

end Foundations.LinearSigma.Generic
