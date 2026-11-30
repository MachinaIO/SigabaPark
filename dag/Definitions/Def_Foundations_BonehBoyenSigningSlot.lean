import Definitions.Def_Foundations_BonehBoyenSignerLoss
import Definitions.Def_Foundations_BonehBoyenSGMachine

/-! # Installing the clocked signing routines at the primitive interface

The caller supplies the other two slots. The assembled implementation
runs the specified tape program whenever the signature game calls sign.
-/
namespace Foundations.BonehBoyen.SigningSlot
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ShamirRoot CurveField

noncomputable def install (other : Impl Signature.sig) (S : Stage) : Impl Signature.sig where
  machine alg := if alg=Signature.Alg.sign then S.M else other.machine alg
  deterministic alg h := by
    have ne : alg≠Signature.Alg.sign := by
      rintro rfl
      simp [Signature.sig,Signature.Alg.keyGen,Signature.Alg.sign] at h
    simpa only [ne,ite_false] using other.deterministic alg h

theorem cost (other : Impl Signature.sig) (S : Stage) :
    ((install other S).machine .sign).cost≤S.bound := S.cost

theorem sg (g : Group) (hv : g.curve.Valid) (hq : 1<g.q)
    (p : PRF.Params) (i : Impl PRF.sig) (wf : PRF.WellFormed p i)
    (hin : Sampler.width g.q=p.inLen) (hout : W g.q≤p.outLen)
    (q : Signature.Params) (other : Impl Signature.sig)
    (k : Word) (hk : k.length=p.keyLen) (l : ℕ) (hl : l≤g.q.log2)
    (a b m : Fin g.q) (hm : m.val<2^l) :
    let S := SGMachine.stage g p i (Signature.paramsWord q).length l
    ((install other S).machine .sign).cost≤S.bound ∧
      Signature.sign q (install other S) (SGMachine.keyWord g a b k) (toBits l m.val) =
        (SG.sign g p i ⟨a,b,k⟩ m).map (fun s => SignMachine.signature g s.1 s.2) := by
  refine ⟨cost ..,?_⟩
  unfold Signature.sign out1 Impl.run
  simp only [install,ite_true]
  rw [SGMachine.run g hv hq p i wf hin hout _ k hk l hl a b m hm,PMF.map_comp,PMF.map_comp]
  congr 1
  funext s
  dsimp only [Function.comp_apply]
  change (decodeTuple 1 (encodeTuple [_])).getD 0 [] = _
  rw [show ∀ w : Word, decodeTuple 1 (encodeTuple [w])=[w] from fun w => decodeTuple_encodeTuple [w]]
  rfl

theorem bb (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (p : Signature.Params)
    (other : Impl Signature.sig) (l t : ℕ) (hl : l≤g.q.log2)
    (a b m : Fin g.q) (hm : m.val<2^l) (H : Pairing.BasePoint) (hH : CurvePoint.reduced g.curve H) :
    let S := RandomSigner.stage g (Signature.paramsWord p).length l t
    ((install other S).machine .sign).cost≤S.bound ∧
      Signature.sign p (install other S) (RandomSigner.skWord g a b H) (toBits l m.val) =
        (NumberKit.expSampler (g.q-1) t).map fun j =>
          SignMachine.signature g (SignMachine.nonce g a b m (j+1)) (g.curve.smul (inverse g (j+1)) H) := by
  exact ⟨cost ..,SignerLoss.signature_run g hv hq p _ l t rfl hl a b m hm H hH⟩
end Foundations.BonehBoyen.SigningSlot
