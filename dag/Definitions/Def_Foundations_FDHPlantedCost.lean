import Definitions.Def_Foundations_FDHChallengeCost
import Definitions.Def_Foundations_FDHPlantedInverter

/-! # Uniform description-inclusive cost of the selective ROM inverter -/
namespace Foundations.FDHPlantedCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog ROM MerkleBounds GGMHM GlueP ElGamalM
open FDHNativeCost FDHPlantedInverter FDHImageProcessor FDHTargetProcessor

theorem processor (pub : Bool) (m : Word) (B : ℕ) (N : Machine) :
    let Z := B+m.length+N.cost+1
    (FDHTargetProcessor.machine pub m B N).cost ≤
      250000000000*(KM*(1000*Z)^2)*(KM*(1000*Z)^2)*(4*(16*B+12)+15921400)*N.cost := by
  intro Z
  have tm := N.time_le_cost
  have front : (parser (mark pub m B) B).cost≤KM*(1000*Z)^2 := by
    apply (cost_parseM_le _ (preFlags ..).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    cases pub <;> simp [mark,branch,pcount,pcount_putW,pcount_frmL,Z] <;> omega
  have back : (parser FDHTargetProcessor.finish (N.time+B+1)).cost≤KM*(1000*Z)^2 := by
    apply (cost_parseM_le _ (show FDHTargetProcessor.finish.LoopFree from ⟨trivial,trivial,trivial⟩) _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [FDHTargetProcessor.finish,pcount,Z];omega
  apply (Carry.cost_carry_le ..).trans
  unfold Carry.carryFactor Carry.onFirstFactor
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ front) back))

structure Args where
  h : ROM.Params
  p : TDF.Params
  i : SigabaNeo.Impl TDF.sig
  pk : Word
  m : Word
  input : Word
  A : Machine 2
  V : ℕ
def base (u : Args) : FDHNativeCost.Inputs :=
  ⟨u.h,TDF.paramsWord u.p,u.pk,u.i.machine TDF.Alg.eval,u.A⟩
def width (u : Args) := size (base u)+u.m.length+u.input.length+u.V
abbrev P (f : Args → ℕ) := Poly width f
private abbrev c (k : ℕ) : P (fun _ => k) := MerkleBounds.const k
set_option maxHeartbeats 1600000 in
theorem uniform : ∃ K d : ℕ,∀ u : Args,(inverter u.h u.p u.i u.pk u.m u.input u.A u.V).cost≤K*(width u+1)^d := by
  let B := fun u => budget (base u)
  let Z := fun u => size (base u)+1
  let ps := fun u : Args => FDHNativeRelay.ports u.h (TDF.paramsWord u.p) u.pk (u.i.machine TDF.Alg.eval) u.A.time
  have z : P Z := linear (by intro u;unfold Z width;omega)
  have b : P B := linear (by
    intro u
    have tm : u.A.time≤u.A.cost := by unfold Machine.cost;omega
    dsimp [B,budget,FDHNativeRelay.cap,width,FDHNativeCost.size,base];omega)
  have a : P (fun u => u.A.cost) := linear (by intro u;dsimp [width,FDHNativeCost.size,base];omega)
  have mc : P (fun u => (u.i.machine TDF.Alg.eval).cost) := linear (by intro u;dsimp [width,FDHNativeCost.size,base];omega)
  have l : P (fun u => u.h.outLen) := linear (by intro u;dsimp [width,FDHNativeCost.size,base];omega)
  have h : P (fun u => u.h.maxInput) := linear (by intro u;dsimp [width,FDHNativeCost.size,base];omega)
  have m : P (fun u => u.m.length) := linear (by intro u;unfold width;omega)
  have x : P (fun u => u.input.length) := linear (by intro u;unfold width;omega)
  have v : P (fun u => u.V) := linear (by intro u;unfold width;omega)
  have sq := ((c 1000).mul z).pow 2
  have parse := (c KM).mul sq
  have first := ((c 250000000000).mul parse).mul parse
  have factor := ((c 4).mul (((c 24).mul b).add (c 12))).add (c 15921400)
  have mid := ((c 500000).mul mc).mul ((c (KM+6*3^42*65*241)).mul sq)
  have p1 : P (fun u => (ps u 1).cost) := ((first.mul factor).mul mid).of_le (fun u => processor_cost (base u))
  have n := ((c 4).mul b).add (c 2)
  have p0 : P (fun u => (ps u 0).cost) := ((c KM).mul (((n.add (((c 8).mul n).add (c 14))).add (c 1)).pow 2)).of_le
    (fun u => by simpa [ps,FDHNativeRelay.ports,B,budget,base] using ROMKDF.SlotTape.cost (4*B u+2) 0)
  have port (o : Fin 2) (pc : P (fun u => (ps u o).cost)) :
      P (fun u => (processors u.h (TDF.paramsWord u.p) u.pk u.m (u.i.machine TDF.Alg.eval) u.A.time o).cost) := by
    have sz := (((b.add m).add pc).add (c 1))
    have pp := (c KM).mul (((c 1000).mul sz).pow 2)
    have ff := ((c 4).mul (((c 16).mul b).add (c 12))).add (c 15921400)
    exact (((((c 250000000000).mul pp).mul pp).mul ff).mul pc).of_le (fun u => processor _ _ _ _)
  let R := fun u : Args => relay u.h (TDF.paramsWord u.p) u.pk u.m (u.i.machine TDF.Alg.eval) u.A
  obtain ⟨K,d,red⟩ := ThresholdGSFlatRelayCost.uniform
  have relayCost : P (fun u => (R u).cost) :=
    ((c K).mul (((((a.add l).add (port 0 p0)).add (port 1 p1)).add (c 1)).pow d)).of_le
      (fun u => red ⟨_,u.A,u.h.outLen⟩)
  obtain ⟨k,e,closed⟩ := FDHChallengeCost.uniform
  let D := fun u : Args => FDHChallengeCache.packet u.h (R u) u.input u.m u.V
  have full : P (fun u => (D u).cost) :=
    ((c k).mul (((((((h.add l).add relayCost).add x).add m).add v).add (c 1)).pow e)).of_le
      (fun u => closed ⟨u.h,R u,u.input,u.m,u.V⟩)
  have t := a.of_le (fun u => (show u.A.time≤u.A.cost by unfold Machine.cost;omega))
  have sl := ((c KM).mul (((t.add ((c 2).mul (((c 8).mul t).add (c 14)))).add (c 1)).pow 2)).of_le
    (fun u => ROMKDF.SlotTape.cost u.A.time 1)
  exact (((c 500000).mul full).mul sl).of_le (fun u => Machine.cost_andThenLin_le_mul ..)
end Foundations.FDHPlantedCost
