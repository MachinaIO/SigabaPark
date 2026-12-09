import Definitions.Def_Foundations_Yao_AuthRedOrdinaryCost
import Definitions.Def_Foundations_Yao_AuthRedMachine

/-! Polynomial clock and description bounds for the terminal reduction. -/
namespace Foundations.Yao.AuthRedBounds
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling GlueP GGMHM ElGamalM PrepWriter MerkleBounds

abbrev Args := AuthRedOrdinaryCost.Args
abbrev P := AuthRedOrdinaryCost.P
theorem maximum {f g : Args → ℕ} (hf : P f) (hg : P g) : P (fun a => max (f a) (g a)) :=
  (hf.add hg).of_le fun a => by omega

theorem comp {f g : Args → Machine} (hf : P (fun a => (f a).cost)) (hg : P (fun a => (g a).cost)) :
    P (fun a => ((f a).andThenLin (g a)).cost) :=
  (((MerkleBounds.const 500000).mul hf).mul hg).of_le (fun a => Machine.cost_andThenLin_le_mul ..)
theorem time {f : Args → Machine} (hf : P (fun a => (f a).cost)) : P (fun a => (f a).time) :=
  hf.of_le fun a => (f a).time_le_cost
theorem carry {f : Args → Machine} {n : Args → ℕ} (hf : P (fun a => (f a).cost)) (hn : P n) :
    P (fun a => (Carry.onFirst (f a) (n a)).cost) := by
  apply Poly.of_le _ (fun a : Args => Carry.cost_onFirst_le (f a) (n a))
  unfold Carry.onFirstFactor;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
theorem hsec : P (fun a => a.p.secBits) := linear fun a => by unfold AuthRedOrdinaryCost.size PrepCost.size;omega
theorem hinputs : P (fun a => a.p.inputs) := linear fun a => by unfold AuthRedOrdinaryCost.size PrepCost.size;omega
theorem houtputs : P (fun a => a.p.outputs) := linear fun a => by unfold AuthRedOrdinaryCost.size PrepCost.size;omega
theorem hgates : P (fun a => a.p.gates) := linear fun a => by unfold AuthRedOrdinaryCost.size PrepCost.size;omega
theorem hk : P (fun a => a.k) := linear fun a => by unfold AuthRedOrdinaryCost.size PrepCost.size;omega
theorem hκ : P (fun a => a.κ) := linear fun a => by unfold AuthRedOrdinaryCost.size PrepCost.size;omega
theorem hι : P (fun a => a.ι) := linear fun a => by unfold AuthRedOrdinaryCost.size PrepCost.size;omega
theorem hT : P (fun a => a.T) := linear fun a => by unfold AuthRedOrdinaryCost.size PrepCost.size;omega
theorem hM : P (fun a => a.M.cost) := linear fun a => by unfold AuthRedOrdinaryCost.size PrepCost.size;omega
theorem hA : P (fun a => a.A.cost) := linear fun a => by unfold AuthRedOrdinaryCost.size PrepCost.size;omega
theorem hnw : P (fun a => nW a.p) := by
  have binputs := hinputs
  have bgates := hgates
  unfold nW;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
theorem hcc : P (fun a => coinCount a.p a.κ) := by
  have bnw := hnw
  have bκ := hκ
  unfold coinCount;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
theorem hcb : P (fun a => circuitBound a.p) := by
  have bnw := hnw
  have bgates := hgates
  have boutputs := houtputs
  unfold circuitBound;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
theorem hsl : P (fun a => OneShotSeed.slots a.p a.κ) := by
  have bnw := hnw
  have bgates := hgates
  have bκ := hκ
  unfold OneShotSeed.slots;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
theorem hE : P (fun a => AuthRedChannel.bound a.p a.κ) := by
  have bcc := hcc
  have bcb := hcb
  have binputs := hinputs
  unfold AuthRedChannel.bound AuthRedState.bound;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
theorem hbits : P (fun a => PrepBank.bits a.p a.κ) := by
  have bκ := hκ
  have bgates := hgates
  unfold PrepBank.bits HybridRecords.width HybridLayout.blockWidth;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
theorem hspace : P (fun a => PrepBank.space a.p a.κ) := by
  have bnw := hnw
  have bbits := hbits
  unfold PrepBank.space;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
theorem hpw : P (fun a => (PRF.paramsWord (prfParams a.k a.κ a.ι)).length) := by
  have bk := hk
  have bκ := hκ
  have bι := hι
  simp only [PRF.paramsWord,prfParams,PRFMAC.length_four,unary,List.length_replicate];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
theorem hz : P (fun a => (zStar a.p a.ι).length) := by
  have bι := hι
  simp only [zStar,length_pt];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
theorem hmt : P (fun a => a.M.time) := by
  exact time hM
theorem hatime : P (fun a => a.A.time) := by
  exact hA.of_le (fun a => by unfold Machine.cost;omega)
theorem hlimit : P (fun a => AuthRedDriver.limit a.p a.κ) := by
  have bnw := hnw
  have bgates := hgates
  have bκ := hκ
  have binputs := hinputs
  have boutputs := houtputs
  have bsec := hsec
  simp only [AuthRedDriver.limit,stepReplyBound,paramsWord,PRFMAC.length_four,unary,List.length_replicate];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)

end Foundations.Yao.AuthRedBounds
