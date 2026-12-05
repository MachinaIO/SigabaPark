import Definitions.Def_Foundations_ThresholdBLSSource

/-! The accountable source game decodes a designated victim before honest keys are sampled.
A malformed final packet loses through the empty signer set. -/
namespace Foundations.ThresholdBLSAccountSource
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSFraming ThresholdBLSSource
open SigabaNeo.Lattices.Algo Probability.PMF
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)

def victim (c : Choice) : Option (Fin c.n) := match (List.finRange c.n).filter (fun i => c.bits[i.val]?.getD false) with
  | [v] => some v
  | _ => none

noncomputable def output (N : ℕ) (w : W) : Output (Fin N) M := Id.run do
  let [m,bits,s] := fields 3 w | return (default,∅,[])
  let some msg := decodeBy code m | return (default,∅,[])
  if encodeTuple [m,bits,s] ≠ w ∨ bits.length ≠ N then return (default,∅,[])
  return (msg,Finset.univ.filter (fun i : Fin N => bits[i.val]?.getD false),s)

def view (c : Choice) (pub : Fin c.n → W) (leaked : Fin c.n → F P) :=
  encodeTuple [c.state,encodeTuple (List.ofFn pub),
    encodeTuple (List.ofFn fun i => toBits (P.val.q.log2+1) (leaked i).val)]

noncomputable def client (A : Adversary) (c : Choice) : ThresholdBLSIndependent.Client (Fin c.n) M P :=
  fun pub sec => (output code c.n) <$> A.attack.machine.runOracle A.attack.time (view P c pub sec)

open Classical in
noncomputable def experiment (A : Adversary) (cap : Limits) (input : W) (Q : ℕ) :=
  (start A cap input).bind fun
  | none => PMF.pure false
  | some c => match victim c with
    | none => PMF.pure false
    | some v =>
      (pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind fun H =>
      (uniformOfFintype (Fin c.n → F P)).bind fun a =>
      (A.attack.runWith (BLSForgery.handler P code Q (scalar P (a v)) (scalar P ∘ (ThresholdBLSSecurity.field P ∘ H)))
        (view P c (fun i => P.val.g2 (a i).val) (leak P v a)) []).map fun z =>
        decide (won P v c.d a (ThresholdBLSSecurity.field P ∘ H) (output code c.n z.1,z.2))

theorem agreement (A : Adversary) (cap : Limits) (input : W) (Q : ℕ) :
    experiment P code A cap input Q=(start A cap input).bind fun
    | none => PMF.pure false
    | some c => match victim c with
      | none => PMF.pure false
      | some v => (pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind fun H =>
        (uniformOfFintype (Fin c.n → F P)).bind fun a =>
          ThresholdBLSIndependent.frame P code v c.d Q (client P code A c) a (ThresholdBLSSecurity.field P ∘ H) := by
  unfold experiment
  apply congrArg (PMF.bind _)
  funext o
  cases o with
  | none => rfl
  | some c =>
    cases hv : victim c with
    | none => simp [hv]
    | some v =>
      simp only [hv]
      unfold ThresholdBLSIndependent.frame client
      simp only [ProbOracleComp.runWith_map,PMF.map_comp]
      rfl

end Foundations.ThresholdBLSAccountSource
