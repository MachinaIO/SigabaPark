import Definitions.Def_Foundations_ThresholdBLSProductMatrix

open Foundations
open Foundations.ThresholdBLSProductMatrix
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing ThresholdBLSLinear GenericThresholdSig
open Cslib.Crypto.Protocols.SecretSharing
open ThresholdBLSProductTape (entry)
variable {q n : ℕ} [NeZero q]
variable (P : Certified.Params) {N : ℕ} (p : Shamir.Params (F P) (Fin N))

theorem solution (w : ℕ) (hw : 2*P.val.q≤2^w) (J : Finset (Fin N)) (denied : ¬Shamir.authorized p J) :
    (shamir P p w).run (List.ofFn fun j => decide (j∈J))=
      PMF.pure (encodeTuple (List.ofFn (fun i => toBits w (ThresholdBLSEmbedding.slope P
        (ThresholdBLSShamir.matrix P p) (ThresholdBLSShamirProduct.direction P p J denied) i).val))) := by
  apply Foundations.ThresholdBLSProductMatrix.slopes <;> assumption
