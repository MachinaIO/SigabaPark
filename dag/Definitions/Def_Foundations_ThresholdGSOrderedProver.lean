import Definitions.Def_Foundations_ThresholdGSPhysicalProof
import Definitions.Def_Foundations_ThresholdGSStrongOrdinary

/-! # Correct statement order in the physical GS share prover
The reconstruction tape supplies (verification key, ciphertext base, decryption share).
The common Chaum–Pedersen relation expects (base, key, share). The physical adapter
performs that permutation before both statement encoding and oracle programming. -/
namespace Foundations.ThresholdGSOrderedProver
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open DLog ChaumPedersen LinearSigma FiatShamirROMProgramming
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter ThresholdGSProofStore ThresholdGSReportExecution
open scoped ENNReal

def nestW (B : ℕ) (pw : ROM.Word) := let f:=field B;tuple [lit pw,f 4,tuple [f 2,tuple [f 1,f 3]]]
noncomputable def nest (B : ℕ) (pw : ROM.Word) := route B [1,2,3,4] (nestW B pw)
theorem nest_run (B : ℕ) (pw v u w st : ROM.Word) (h : (encodeTuple [v,u,w,st]).length≤B) :
    (nest B pw).M.run (encodeTuple [v,u,w,st]) = PMF.pure (encodeTuple [pw,st,encodeTuple [u,encodeTuple [v,w]]]) := by
  rw [nest,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[v,u,w,st]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [nestW,value_tuple,lit,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l v (by simp)),List.take_of_length_le (l u (by simp)),List.take_of_length_le (l w (by simp)),List.take_of_length_le (l st (by simp))]

noncomputable def stage (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t B n : ℕ) :=
  chain (ThresholdGSFlatProofPort.unpack B) (fun b => chain (nest b (SigmaProtocol.paramsWord (rel P hv) p)) (fun c =>
    ThresholdGSShareProofMachine.proofPort P p t c n))

def rowWord (P : ZpParams) (hv : P.Valid) (y : (rel P hv).Y) : ROM.Word :=
  encodeTuple [groupWord P hv y.2.1,groupWord P hv y.1,groupWord P hv y.2.2]

theorem physical (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t B n : ℕ)
    (y : (rel P hv).Y) (s : ROM.State) (hw : (SigmaProtocol.paramsWord (rel P hv) p).length≤n)
    (hy : ((rel P hv).encY y).length≤n) (hl : p.chalLen≤n) (hc : 2^p.chalLen≤P.q)
    (hi : (encodeTuple [[],stateWord s,rowWord P hv y]).length≤B) :
    step (ThresholdGSOrderedProver.stage P hv p t B n).M (stateWord s) (groupWord P hv y.1)
      (groupWord P hv y.2.1,groupWord P hv y.2.2) =
      (simulated p (implementation P p t) y s ((rel P hv).encY y)).map (fun r => (r.1,stateWord r.2)) := by
  apply OPRFOneMorePairResult.exact
  apply pure_chain _ _ _ _ (ThresholdGSFlatProofPort.unpack_run B [] (stateWord s) _ _ _ hi)
  intro fit
  apply pure_chain _ _ _ _ (nest_run _ (SigmaProtocol.paramsWord (rel P hv) p) _ _ _ _ fit)
  intro fit
  apply pure_chain _ _ _ _ (ThresholdGSShareProofRoutes.request_run _ _ _ _ fit)
  exact fun cap => ThresholdGSShareProofMachine.run P hv p t _ n y s hw hy hl hc cap

theorem rounded (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t B n : ℕ)
    (b a : ZMod P.q) (s : ROM.State)
    (hw : (SigmaProtocol.paramsWord (rel P hv) p).length≤n)
    (hy : ((rel P hv).encY (ThresholdGSChaumPedersenLoss.statement b a)).length≤n)
    (hl : p.chalLen≤n) (hc : 2^p.chalLen≤P.q) (ht : P.q*2^p.secBits≤2^t)
    (hi : (encodeTuple [[],stateWord s,rowWord P hv (ThresholdGSChaumPedersenLoss.statement b a)]).length≤B) :
    let y : (rel P hv).Y := ThresholdGSChaumPedersenLoss.statement b a
    Probability.CloseTo (step (ThresholdGSOrderedProver.stage P hv p t B n).M (stateWord s) (groupWord P hv y.1)
      (groupWord P hv y.2.1,groupWord P hv y.2.2))
      ((real p (implementation P p t) ⟨FiatShamirROMChaumPedersen.capacity P,p.chalLen⟩ a y s ((rel P hv).encY y)).map
        (fun r => (r.1,stateWord r.2)))
      (s.table.length*FiatShamirROMChaumPedersen.atom P.q t+((2:ℝ≥0∞)^p.secBits)⁻¹) := by
  intro y
  rw [physical P hv p t B n y s hw hy hl hc hi]
  exact (ThresholdGSChaumPedersenLoss.one P hv p t hc ht b a s).symm.map _


open Cslib.Crypto.Protocols.SecretSharing ROMStatefulDriver
variable {N m : ℕ}
noncomputable def native (group : DLog.ZpParams) (hv : group.Valid) [Fact group.q.Prime] [NeZero group.p]
    (params : Shamir.Params (ZMod group.q) (Fin N)) (corrupt : Finset (Fin N)) (enumerate : Fin m ≃ corrupt)
    (b t B n tableCap : ℕ) (g : (ZMod group.p)ˣ) (sp : SigmaProtocol.Params) (A : Machine 4) (nin out : ℕ) : Machine 3 :=
  let Q := ThresholdGSStrongOrdinary.plan (P:=group.p) params corrupt enumerate group.width b B
    (fun c => ThresholdGSBoundedHash.stage ⟨FiatShamirROMChaumPedersen.capacity group,sp.chalLen⟩ c tableCap n)
    (ThresholdGSOrderedProver.stage group hv sp t B n).M
  let I := ThresholdGSProgrammableSetup.machine params corrupt enumerate group.width b t g
  ThresholdGSStrongOrdinary.reducer (ThresholdGSStrongOrdinary.code Q I B) A nin out

end Foundations.ThresholdGSOrderedProver
