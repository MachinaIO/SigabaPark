import Definitions.Def_Foundations_ThresholdBLSShamirFinalize

/-! A complete clocked Shamir installer at given public dimensions accepts the runtime bitmap, challenge key and auxiliary state together. -/
namespace Foundations.ThresholdBLSShamirInstall
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSRowTape
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSTwistPorts ThresholdBLSEmbedding
open Cslib.Crypto.Protocols.SecretSharing
open PrimeShamirTapeSchemes (pack)
open Cascade.PacketChain
variable (P : Certified.Params) {N : ℕ} (p : Shamir.Params (F P) (Fin N))
noncomputable def bundle (t : ℕ) :=
  let S := ThresholdBLSShamirSetup.machine P p t
  ShamirRoot.seq ⟨S,S.cost,le_rfl⟩ (ThresholdBLSShamirFinalize.compact P N)
noncomputable def machine (t B : ℕ) := carry (ThresholdBLSShamirRoutes.prepare B) (fun _ => bundle P p t)
  (ThresholdBLSShamirFinalize.finish P N)
theorem bundled (J : Finset (Fin N)) (denied : ¬Shamir.authorized p J) (a : F P) (t : ℕ) :
    let mat := ThresholdBLSShamir.matrix P p
    let u := ThresholdBLSShamirProduct.direction P p J denied
    let pk := P.val.g2 a.val
    let c := pack (k P) (slope P mat u)
    (bundle P p t).M.run (encodeTuple [List.ofFn (fun i => decide (i∈J)),pk])=(ThresholdBLSCoins.vector P t).map fun r =>
      ThresholdBLSShamirFinalize.packet P N (fun i => P.val.g2 (mat i (a,r+a • u)).val) pk c (offset P mat r) := by
  intro mat u pk c
  have h := ThresholdBLSShamirSetup.run P p J denied a t
  dsimp only at h
  rw [bundle,ShamirRoot.seq,Machine.run_andThenLin,h,PMF.bind_map,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _);funext r
  exact ThresholdBLSShamirFinalize.compact_run P N _ _ _ _ (fun _ => point_len ..) (point_len ..) (by simp [c])

theorem run (J : Finset (Fin N)) (denied : ¬Shamir.authorized p J) (a : F P) (state : W) (t B : ℕ) :
    let mat := ThresholdBLSShamir.matrix P p
    let u := ThresholdBLSShamirProduct.direction P p J denied
    let pk := P.val.g2 a.val
    let b := fun i => decide (i∈J)
    let vs := encodeTuple [List.ofFn b,pk,state]
    vs.length≤B → (machine P p t B).M.run vs=(ThresholdBLSCoins.vector P t).map fun r =>
      ThresholdBLSLocal.privateRecord P mat u r (encodeTuple [state,pk,encodeTuple (List.ofFn fun i => P.val.g2 (mat i (a,r+a • u)).val),
        encodeTuple (List.ofFn fun i => if b i then bits P (offset P mat r i) else [])]) := by
  intro mat u pk b vs hl
  let c := pack (k P) (slope P mat u)
  let pub := fun r i => P.val.g2 (mat i (a,r+a • u)).val
  let enc := fun r => ThresholdBLSShamirFinalize.packet P N (pub r) pk c (offset P mat r)
  let out := fun r => ThresholdBLSLocal.privateRecord P mat u r (encodeTuple [state,pk,encodeTuple (List.ofFn (pub r)),
    encodeTuple (List.ofFn fun i => if b i then bits P (offset P mat r i) else [])])
  change _=(ThresholdBLSCoins.vector P t).map out
  rw [←PMF.bind_pure_comp]
  apply carry_run _ _ _ _ (encodeTuple [List.ofFn b,pk]) [List.ofFn b,state] (ThresholdBLSShamirRoutes.prepare_run B _ _ _ hl)
    (ThresholdBLSCoins.vector P t) enc (fun _ => bundled P p J denied a t) (fun r => PMF.pure (out r))
  intro r _ h
  exact ThresholdBLSShamirFinalize.finish_run P N _ (pub r) pk c state (offset P mat r) b h

end Foundations.ThresholdBLSShamirInstall
