import Definitions.Def_Foundations_ThresholdBLSInstallTape
import Definitions.Def_Foundations_ThresholdBLSKernel

/-! For a fixed public coalition and fixed launch state the actual ordinary BLS machine
attains the bounded-rejection lower bound after averaging keys and the shared hash oracle. -/
namespace Foundations.ThresholdBLSFixedGame
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSecurity ThresholdBLSOracle
open ThresholdBLSEmbedding (offset slope)
open Probability.PMF
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable {N d : ℕ} (mat : Fin N → ThresholdSpanSharing.Form (F P) (Fin d → F P))
variable (J : Finset (Fin N)) (state : W) (A : Machine 2)

def rows := ((List.finRange N).filter (fun i => decide (i∈J))).map mat
noncomputable def direction := ThresholdBLSKernel.direction P (rows P mat J)

noncomputable def machine (t : ℕ) := ThresholdBLSInstalled.machine P N
  (ThresholdBLSInstallTape.machine P mat (direction P mat J) J state t) A

noncomputable def client : Client P J := fun pk pub sec =>
  A.machine.runOracle A.time (ThresholdBLSSource.view P state pk J pub sec)

noncomputable def play (Q : ℕ) (a : BLSGroupROM.Scalar P) (H : M → BLSGroupROM.Scalar P) (r : Fin d → F P) :=
  let share := fun i => mat i (field P a,r)
  (A.runWith (real P code (fun ss => encodeTuple (List.ofFn ss)) share (field P ∘ H) Q)
    (ThresholdBLSSource.view P state (P.val.g2 a.val) J (fun i => P.val.g2 (share i).val) (fun i => share i)) []).map
    (fun z => BLSForgery.finish P code a H z.1 z.2)

theorem installed (denied : ¬ThresholdSpanSharing.accepts mat J) (Q t : ℕ)
    (a : BLSGroupROM.Scalar P) (H : M → BLSGroupROM.Scalar P) :
    (((machine P mat J state A t).runWith (BLSForgery.handler P code Q a H) (P.val.g2 a.val) []).map
      (fun z => BLSForgery.finish P code a H z.1 z.2)) =
      (ThresholdBLSCoins.vector P t).bind (fun r => play P code mat J state A Q a H (r+field P a • direction P mat J)) := by
  let u := direction P mat J
  let x := field P a
  have val : x.val=a.val := ZMod.val_natCast_of_lt a.isLt
  have hh : ThresholdBLSLinear.scalar P ∘ (field P ∘ H)=H := funext fun m => scalar_field P (H m)
  let I := ThresholdBLSInstallTape.machine P mat u J state t
  have h := ThresholdBLSInstalled.run P code mat I A u x (field P ∘ H) Q _ _
    (ThresholdBLSInstallTape.run P mat u J state t x)
  rw [hh,val,show ThresholdBLSLinear.scalar P x=a from scalar_field P a] at h
  rw [show (machine P mat J state A t).runWith (BLSForgery.handler P code Q a H) (P.val.g2 a.val) []=_ from h,
    PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext r
  have sec : (fun j : J => offset P mat r j)=(fun j : J => mat j (x,r+x • u)) := by
    funext j
    exact (ThresholdBLSEmbedding.corrupt P mat u r j x (ThresholdBLSKernel.hidden P mat J denied j j.property)).symm
  simp only [play,sec,x,u,val]

theorem commute {X Y Z O : Type} (μ : PMF X) (ν : PMF Y) (ρ : PMF Z) (f : X → Y → Z → PMF O) :
    (μ.bind fun x => ν.bind fun y => ρ.bind (f x y))=(ρ.bind fun z => μ.bind fun x => ν.bind fun y => f x y z) := by
  conv_lhs =>
    enter [2,x]
    rw [PMF.bind_comm ν]
  rw [PMF.bind_comm μ]

theorem bound (denied : ¬ThresholdSpanSharing.accepts mat J) (t Q : ℕ) :
    ThresholdBLSCoins.survival t ^ d * prob (game P code mat (fun ss => encodeTuple (List.ofFn ss))
      J (client P J state A) Q) (BLSMarking.eligible Q) ≤
    prob (BLSForgery.experiment P code Q (machine P mat J state A t)) (BLSMarking.eligible Q) := by
  let f := fun a H r => play P code mat J state A Q a H (r+field P a • direction P mat J)
  let μ := BLSGroupROM.uniformScalar P
  let ν := pi (fun _ : M => BLSGroupROM.uniformScalar P)
  have src : game P code mat (fun ss => encodeTuple (List.ofFn ss)) J (client P J state A) Q=
      μ.bind fun a => ν.bind fun H => (uniformOfFintype (Fin d → F P)).bind (f a H) := by
    unfold game
    apply congrArg (PMF.bind μ)
    funext a
    apply congrArg (PMF.bind ν)
    funext H
    rw [PMF.map_bind]
    exact (ThresholdBLSEmbedding.joint P (field P a) (direction P mat J) (play P code mat J state A Q a H)).symm
  have dst : BLSForgery.experiment P code Q (machine P mat J state A t)=
      μ.bind fun a => ν.bind fun H => (ThresholdBLSCoins.vector P t).bind (f a H) := by
    unfold BLSForgery.experiment
    apply congrArg (PMF.bind μ)
    funext a
    apply congrArg (PMF.bind ν)
    funext H
    exact (PMF.bind_pure_comp ..).trans (installed P code mat J state A denied Q t a H)
  rw [src,dst,commute μ ν _ f,commute μ ν _ f]
  simpa only [Fintype.card_fin] using ThresholdBLSCoins.event P t
    (fun r => μ.bind fun a => ν.bind fun H => f a H r) (BLSMarking.eligible Q)

end Foundations.ThresholdBLSFixedGame
