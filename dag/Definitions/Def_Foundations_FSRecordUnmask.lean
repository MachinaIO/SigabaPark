import Definitions.Def_Foundations_FSMixedDecrypt
import Definitions.Def_Foundations_GQCost

/-! # Native extraction and unmasking of a signed ElGamal ROM batch entry
The tape invokes the committed Schnorr extractor on its two accepting transcripts.
It retains the public key and masked message, then computes the negative modular
power using the recovered exponent. The secret decryption exponent is absent
from the input and appears only in the correctness theorem. -/
set_option maxRecDepth 8192
namespace Foundations.FSRecordUnmask
open Cslib SigabaNeo ROM DLog SigmaProtocol SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo
open RSAHashWires RSAHashStages ShamirRoot GQTape SchnorrM.SchnorrImpl
def args (P : ZpParams) := tuple [.cat (.reg 1) (.literal (toBits P.width P.p)),.literal [true],
  .reg 1,.literal (toBits P.width P.p),.reg 2,.payload (Sw P) (.reg 0)]
noncomputable def arithmetic (P : ZpParams) := seq
  (route [2*Sw P+1,P.width,P.width] (args P)) (signed P.width (Sw P))
theorem power (P : ZpParams) (hv : P.Valid) (u e : U P.p) (x : ℕ) (hx : x<P.q) :
    (arithmetic P).M.run (encodeTuple [encodeTuple [Schnorr.sc P x],word P.width u,word P.width e])=
      PMF.pure (encodeTuple [Schnorr.grp P (((e : ZMod P.p)*((u : ZMod P.p)^x)⁻¹)).val]) := by
  letI := Schnorr.fact_p hv
  have hn := DHM.DHImpl.valid_facts hv
  have pow := groupPower P.width (Sw P) P.p hn.1 hn.2.2.2 u e x (lt_two_pow_Sw hx) true
  have len := length_sc (P:=P) x
  have eq := payload_frame (Schnorr.sc P x) []
  rw [len] at eq
  simp only [List.append_nil,sc_eq] at eq
  rw [arithmetic,followed _ _ _ _ (route_run _ _ _ (by simp [encodeTuple_cons,encodeTuple_nil,word,len]))]
  simpa [args,eval,word,RSAHashBridge.encodeUnit,AccumulatorSignedPower.input,AccumulatorSignedPower.rest,
    encodeTuple_cons,encodeTuple_nil,eq,sc_eq,grp_eq,signedUnit,inv_pow] using pow

def input (P : ZpParams) (p : SigmaProtocol.Params) (f : FSElGamalBatch.Fork P) :=
  encodeTuple [paramsWord (Schnorr.rel P) p,(Schnorr.rel P).encY f.v,f.t,f.c,f.z,f.d,f.w]
noncomputable def machine (P : ZpParams) (p : SigmaProtocol.Params) (coins B : ℕ) :=
  (Carry.onFirst ((impl P p coins).machine Alg.extract) B).andThenLin (arithmetic P).M
noncomputable def read (v : Word) := (decodeTuple 1 v).getD 0 []
private theorem singleton (raw : Word) (ok : read raw≠[]) : raw=encodeTuple [read raw] := by
  classical
  by_cases good : ∃ xs : List Word,xs.length=1 ∧ encodeTuple xs=raw
  · obtain ⟨xs,hl,rfl⟩ := good
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hl
    simp [read,show decodeTuple 1 (encodeTuple [x])=[x] from decodeTuple_encodeTuple [x]]
  · simp [read,decodeTuple,good,List.replicate_succ] at ok

theorem law (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (coins B secret : ℕ) (cap : 2^p.chalLen≤P.q)
    (u e : U P.p) (f : FSElGamalBatch.Fork P) (key : (u : ZMod P.p)=Schnorr.gen P^secret) (masked : f.e=(e : ZMod P.p))
    (valid : FSElGamalBatch.Valid P p coins f) (fit : (encodeTuple [input P p f,word P.width u,word P.width e]).length≤B) :
    (machine P p coins B).run (encodeTuple [input P p f,word P.width u,word P.width e])=
      PMF.pure (encodeTuple [Schnorr.grp P (FSElGamalBatch.decrypt P secret f).val]) := by
  let M := (impl P p coins).machine Alg.extract
  let raw := M.run (input P p f)
  have proj : raw.map read=extract (R:=Schnorr.rel P) p (impl P p coins) f.v f.t f.c f.z f.d f.w := by
    unfold extract out1 SigabaNeo.Impl.run
    rw [PMF.map_comp];rfl
  have carry : (Carry.onFirst M B).run (encodeTuple [input P p f,word P.width u,word P.width e])=
      raw.map (fun v => encodeTuple [v,word P.width u,word P.width e]) :=
    Carry.run_onFirst M B (input P p f) (encodeTuple [word P.width u,word P.width e]) fit
  rw [machine,Machine.run_andThenLin,carry,PMF.bind_map]
  apply (Probability.PMF.bind_congr_on_support raw _ (fun _ => PMF.pure (encodeTuple [Schnorr.grp P (FSElGamalBatch.decrypt P secret f).val])) ?_).trans (PMF.bind_const ..)
  intro v h
  have mem : read v ∈ (raw.map read).support := (PMF.mem_support_map_iff ..).mpr ⟨v,h,rfl⟩
  rw [proj] at mem
  obtain ⟨c,d,ne,l,r⟩ := valid
  obtain ⟨x,ex,rel⟩ := Schnorr.specialSound_of_laws hv cap (laws p coins hv cap) f.v f.t f.c f.z f.d f.w c d ne l r (read v) mem
  change Schnorr.sc P x.val=read v at ex
  have hx : x.val<P.q := by have := x.isLt;have := hv.2.1.pos;change x.val<P.q-1+1 at *;omega
  have nz : read v≠[] := by rw [←ex];intro zero;have hh := length_sc (P:=P) x.val;rw [zero] at hh;simp [Sw] at hh
  have form := singleton v nz
  rw [←ex] at form
  simp only [Function.comp_apply]
  change (arithmetic P).M.run (encodeTuple [v,word P.width u,word P.width e])=_
  rw [form,power P hv _ _ _ hx]
  simp [FSElGamalBatch.decrypt,masked,key,Schnorr.rel_cast rel,←pow_mul,Nat.mul_comm]
end Foundations.FSRecordUnmask
