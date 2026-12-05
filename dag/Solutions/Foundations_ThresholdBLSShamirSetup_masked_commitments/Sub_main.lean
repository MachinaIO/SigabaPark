import Definitions.Def_Foundations_ThresholdBLSShamirSetup

open Foundations
open Foundations.ThresholdBLSShamirSetup
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSTwistPorts ThresholdBLSEmbedding
open Cslib.Crypto.Protocols.SecretSharing
open PrimeShamirTapeSchemes (pack)
variable (P : Certified.Params) {N : ℕ} (p : Shamir.Params (F P) (Fin N))

theorem solution (J : Finset (Fin N)) (denied : ¬Shamir.authorized p J) (a : F P) (t : ℕ) :
    let mat := ThresholdBLSShamir.matrix P p
    let u := ThresholdBLSShamirProduct.direction P p J denied
    let pk := P.val.g2 a.val
    let c := pack (k P) (slope P mat u)
    (machine P p t).run (encodeTuple [List.ofFn (fun i => decide (i∈J)),pk])=
      (ThresholdBLSCoins.vector P t).map (fun r =>
        encodeTuple [encodeTuple (List.ofFn fun i => P.val.g2 (mat i (a,r+a • u)).val),
          pack (ThresholdBLSSetupMatrix.wordWidth P) (offset P mat r),pk,c]) := by
  apply Foundations.ThresholdBLSShamirSetup.run <;> assumption
