import Definitions.Def_Foundations_ThresholdBLSSlopePack
import Definitions.Def_Foundations_ThresholdBLSRuntimeSetup

/-! One fixed Shamir installation machine accepts a runtime coalition and the ordinary challenge, computes its masking direction and samples the public row commitments. -/
namespace Foundations.ThresholdBLSShamirSetup
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSTwistPorts ThresholdBLSEmbedding
open Cslib.Crypto.Protocols.SecretSharing
open PrimeShamirTapeSchemes (pack)
variable (P : Certified.Params) {N : ℕ} (p : Shamir.Params (F P) (Fin N))
noncomputable def slopes :=
  let S := ThresholdBLSSlopePack.machine P p
  save [N,pointSize P] (.reg 0) ⟨S,S.cost,le_rfl⟩
noncomputable def key (N : ℕ) := route [k P*N,N,pointSize P] (tuple [.reg 2,.reg 0])
noncomputable def machine (t : ℕ) := ((slopes P p).M.andThenLin (key P N).M).andThenLin
  (ThresholdBLSRuntimeSetup.machine P (ThresholdBLSShamir.matrix P p) t)

theorem run (J : Finset (Fin N)) (denied : ¬Shamir.authorized p J) (a : F P) (t : ℕ) :
    let mat := ThresholdBLSShamir.matrix P p
    let u := ThresholdBLSShamirProduct.direction P p J denied
    let pk := P.val.g2 a.val
    let c := pack (k P) (slope P mat u)
    (machine P p t).run (encodeTuple [List.ofFn (fun i => decide (i∈J)),pk])=
      (ThresholdBLSCoins.vector P t).map (fun r =>
        encodeTuple [encodeTuple (List.ofFn fun i => P.val.g2 (mat i (a,r+a • u)).val),
          pack (ThresholdBLSSetupMatrix.wordWidth P) (offset P mat r),pk,c]) := by
  intro mat u pk c
  let bs := List.ofFn (fun i : Fin N => decide (i∈J))
  have hp : pk.length=pointSize P := point_len ..
  have hs : (slopes P p).M.run (encodeTuple [bs,pk])=PMF.pure (encodeTuple [c,bs,pk]) := by
    apply save_run _ _ _ [bs,pk] c (by simp [bs,hp])
    simpa only [eval,List.getElem?_cons_zero,Option.getD_some] using ThresholdBLSSlopePack.run P p J denied
  have hk : (key P N).M.run (encodeTuple [c,bs,pk])=PMF.pure (encodeTuple [pk,c]) := by
    rw [key,route_run _ _ [c,bs,pk] (by simp [c,bs,hp])]
    rfl
  rw [machine,Machine.run_andThenLin,Machine.run_andThenLin,hs,PMF.pure_bind,hk,PMF.pure_bind]
  exact ThresholdBLSRuntimeSetup.setup P mat u a t

end Foundations.ThresholdBLSShamirSetup
