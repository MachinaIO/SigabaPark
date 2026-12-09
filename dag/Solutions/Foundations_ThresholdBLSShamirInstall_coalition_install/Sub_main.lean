import Definitions.Def_Foundations_ThresholdBLSShamirInstall

open Foundations
open Foundations.ThresholdBLSShamirInstall
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSRowTape
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSTwistPorts ThresholdBLSEmbedding
open Cslib.Crypto.Protocols.SecretSharing
open PrimeShamirTapeSchemes (pack)
open Cascade.PacketChain
variable (P : Certified.Params) {N : ℕ} (p : Shamir.Params (F P) (Fin N))

theorem solution (J : Finset (Fin N)) (denied : ¬Shamir.authorized p J) (a : F P) (state : W) (t B : ℕ) :
    let mat := ThresholdBLSShamir.matrix P p
    let u := ThresholdBLSShamirProduct.direction P p J denied
    let pk := P.val.g2 a.val
    let b := fun i => decide (i∈J)
    let vs := encodeTuple [List.ofFn b,pk,state]
    vs.length≤B → (machine P p t B).M.run vs=(ThresholdBLSCoins.vector P t).map fun r =>
      ThresholdBLSLocal.privateRecord P mat u r (encodeTuple [state,pk,encodeTuple (List.ofFn fun i => P.val.g2 (mat i (a,r+a • u)).val),
        encodeTuple (List.ofFn fun i => if b i then bits P (offset P mat r i) else [])]) := by
  apply Foundations.ThresholdBLSShamirInstall.run <;> assumption
