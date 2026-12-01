import Definitions.Def_Foundations_BonehBoyenScheduleSetup
import Definitions.Def_Foundations_BonehBoyenSlotCost
import Definitions.Def_Foundations_BonehBoyenSetupCost

/-! Uniform cost of joint q-SDH initialization. Both work tapes carry the
same native ticket, and every intermediate packet copy is included. -/
namespace Foundations.BonehBoyen.ScheduleCost
open SigabaNeo Cslib PuncturedPoints ShamirRoot RSAHashStages RSAHashWires MerkleBounds
structure Input extends SlotCost.Input where
  δ : F P
  swap : Bool
  E : Evaluator P.val
def keyInput (i : Input) : SetupCost.Input := ⟨i.P,i.d,i.us.length,true,i.swap,
  ScheduleSetup.coefficients i.P i.b i.us,i.δ,i.E⟩
noncomputable def size (i : Input) := SetupCost.size (keyInput i)+SlotCost.size i.toInput+
  SlotCost.raw i.toInput+width (SlotCost.raw i.toInput) [] (tuple [.input,.input])
abbrev B := Poly size
private theorem under {a : Input → Stage} {k : Input → ℕ} (ha : B (fun i => (a i).bound)) (hk : B k) :
    B (fun i => (first (k i) (a i)).bound) := (((const 4).mul hk).add (const 15921400)).mul ha
private theorem flip {k : Input → ℕ} (hk : B k) : B (fun i => (CollisionScan.flip (k i)).bound) := by
  unfold CollisionScan.flip CollisionScan.swap Cascade.PacketRoute.route
  simp only [Yao.PrepWriter.tuple,Yao.PrepWriter.cat,Yao.PrepWriter.framed,Yao.PrepWriter.lit,
    Cascade.PacketRoute.field,Yao.PrepWriter.slice,List.length_nil,List.length_cons]
  with_reducible repeat' first | assumption | exact const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem uniform : ∃ K d : ℕ,∀ i : Input,
    (ScheduleSetup.stage i.P i.d i.b i.δ i.us i.swap i.E).M.cost≤K*(size i+1)^d := by
  let raw := fun i : Input => SlotCost.raw i.toInput
  have r : B raw := linear (by intro i;unfold size;dsimp only [raw];omega)
  have w : B (fun i => width (raw i) [] (tuple [.input,.input])) := linear (by intro i;unfold size;dsimp only [raw];omega)
  have c : B (fun i => (ScheduleSetup.copy i.P i.d).bound) := GQCost.wire r w
  have k : B (fun i => SetupCost.size (keyInput i)) := linear (by intro i;unfold size;omega)
  have s : B (fun i => SlotCost.size i.toInput) := linear (by intro i;unfold size;omega)
  obtain ⟨K,D,h⟩ := SetupCost.stage_uniform
  have key := ((const K).mul ((k.add (const 1)).pow D)).of_le (fun i => h (keyInput i))
  obtain ⟨K',D',h'⟩ := SlotCost.uniform
  have batch : B (fun i => (ScheduleSetup.rows i.P i.d i.b i.us).bound) :=
    ((const K').mul ((s.add (const 1)).pow D')).of_le (fun i => h' i.toInput)
  have recv := under (a:=fun i => SigningSetup.stage i.P i.d i.us.length true i.swap
    (ScheduleSetup.coefficients i.P i.b i.us) i.δ i.E) key c
  have switched := flip recv
  have queue := under batch switched
  have total : B (fun i => (ScheduleSetup.stage i.P i.d i.b i.δ i.us i.swap i.E).bound) :=
    GQCost.sqStage c (GQCost.sqStage recv (GQCost.sqStage switched (GQCost.sqStage queue (flip queue))))
  exact total.of_le fun i => (Stage.cost _)
end Foundations.BonehBoyen.ScheduleCost
