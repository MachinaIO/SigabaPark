import Definitions.Def_Foundations_ThresholdBLSSource

/-! The span-program machine game groups rows by owner and charges the public row cap
against the total number of rows. -/
namespace Foundations.ThresholdBLSGroupedSource
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSelection
open ThresholdBLSOracle ThresholdBLSSecurity SigabaNeo.Lattices.Algo
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)
variable (counts : (n d : ℕ) → Fin n → ℕ)

def rows (c : Choice) := ThresholdBLSSpan.rows (I:=Row (counts c.n c.d)) Sigma.fst c.coalition

def view (c : Choice) (pk : W) (pub : Row (counts c.n c.d) → W) (secret : rows counts c → F P) :=
  encodeTuple [c.state,pk,grouped (counts c.n c.d) pub,grouped (counts c.n c.d) (fun i =>
    if h : i∈rows counts c then toBits (P.val.q.log2+1) (secret ⟨i,h⟩).val else [])]

noncomputable def client (A : Adversary) (c : Choice) : Client P (rows counts c) := fun pk pub sec =>
  A.attack.machine.runOracle A.attack.time (view P counts c pk pub sec)

variable (mat : (n d : ℕ) → Row (counts n d) → ThresholdSpanSharing.Form (F P) (Fin d → F P))

open Classical in
noncomputable def experiment (A : Adversary) (cap : Limits) (maxRows : ℕ) (input : W) (Q : ℕ) :=
  (start A cap input).bind fun
  | none => PMF.pure none
  | some c => if maxRows < ∑ i,counts c.n c.d i ∨ ThresholdSpanSharing.accepts (mat c.n c.d) (rows counts c) then PMF.pure none else
    (BLSGroupROM.uniformScalar P).bind fun a =>
    (Probability.PMF.pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind fun H =>
    ((Probability.PMF.uniformOfFintype (Fin c.d → F P)).bind fun r =>
      let sh := fun i => mat c.n c.d i (field P a,r)
      A.attack.runWith (real P code (grouped (counts c.n c.d)) sh (field P ∘ H) Q)
        (view P counts c (P.val.g2 a.val) (fun i => P.val.g2 (sh i).val) (fun j => sh j)) []).map
        fun z => BLSForgery.finish P code a H z.1 z.2

open Classical in
theorem agreement (A : Adversary) (cap : Limits) (maxRows : ℕ) (input : W) (Q : ℕ) :
    experiment P code counts mat A cap maxRows input Q=(start A cap input).bind fun
    | none => PMF.pure none
    | some c => if maxRows < ∑ i,counts c.n c.d i ∨ ThresholdSpanSharing.accepts (mat c.n c.d) (rows counts c) then PMF.pure none else
      game P code (mat c.n c.d) (grouped (counts c.n c.d)) (rows counts c) (client P counts A c) Q := by
  rfl

end Foundations.ThresholdBLSGroupedSource
