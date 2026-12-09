import Definitions.Def_Foundations_ThresholdBLSProductTape

open Foundations
open Foundations.ThresholdBLSProductTape
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing ThresholdBLSLinear
open Cslib.Crypto.Protocols.SecretSharing
open ThresholdBLSMaskChoice (Entry)
variable {q : ℕ} [NeZero q]
variable (P : Certified.Params) {N : ℕ} (p : Shamir.Params (F P) (Fin N))

theorem solution (w : ℕ) (hw : 2*P.val.q≤2^w) (J : Finset (Fin N)) (denied : ¬Shamir.authorized p J) (i : Fin N) :
    (row P p w i).run (List.ofFn (fun j => decide (j∈J)))=
      PMF.pure (toBits w (ThresholdBLSEmbedding.slope P (ThresholdBLSShamir.matrix P p)
        (ThresholdBLSShamirProduct.direction P p J denied) i).val) := by
  apply Foundations.ThresholdBLSProductTape.slope <;> assumption
