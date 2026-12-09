import Definitions.Def_Foundations_ThresholdGSNativeSimulator

/-! # Connecting the threshold GS share ABI to the physical Chaum–Pedersen prover
A threshold client's statement is a flat triple. The concrete exponentiation
simulator consumes a nested triple and its own serialized Sigma parameters.
The tape changes both inputs before invoking the concrete prover. -/
namespace Foundations.ThresholdGSFlatProofPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open DLog ChaumPedersen LinearSigma FiatShamirROMProgramming
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter ThresholdGSProofStore
open scoped ENNReal

def openW (B : ℕ) := cat (field B 3) (framed (field B 2))
noncomputable def unpack (B : ℕ) := route B [1,2,3] (openW B)
theorem unpack_run (B : ℕ) (outer st v u w : ROM.Word)
    (h : (encodeTuple [outer,st,encodeTuple [v,u,w]]).length≤B) :
    (unpack B).M.run (encodeTuple [outer,st,encodeTuple [v,u,w]]) = PMF.pure (encodeTuple [v,u,w,st]) := by
  rw [unpack,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[outer,st,encodeTuple [v,u,w]]) := (field_len _ _ ha).trans h
  have hs := l st (by simp);have hy := l (encodeTuple [v,u,w]) (by simp)
  simp (config:={decide:=true}) [openW,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le hs,List.take_of_length_le hy]
  simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]

def nestW (B : ℕ) (pw : ROM.Word) := let f:=field B;tuple [lit pw,f 4,tuple [f 1,tuple [f 2,f 3]]]
noncomputable def nest (B : ℕ) (pw : ROM.Word) := route B [1,2,3,4] (nestW B pw)
theorem nest_run (B : ℕ) (pw v u w st : ROM.Word) (h : (encodeTuple [v,u,w,st]).length≤B) :
    (nest B pw).M.run (encodeTuple [v,u,w,st]) = PMF.pure (encodeTuple [pw,st,encodeTuple [v,encodeTuple [u,w]]]) := by
  rw [nest,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[v,u,w,st]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [nestW,value_tuple,lit,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l v (by simp)),List.take_of_length_le (l u (by simp)),List.take_of_length_le (l w (by simp)),List.take_of_length_le (l st (by simp))]

noncomputable def stage (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t B n : ℕ) :=
  chain (unpack B) (fun b => chain (nest b (SigmaProtocol.paramsWord (rel P hv) p)) (fun c =>
    ThresholdGSShareProofMachine.proofPort P p t c n))

def label (P : ZpParams) (hv : P.Valid) (y : (rel P hv).Y) : ROM.Word :=
  encodeTuple [groupWord P hv y.1,groupWord P hv y.2.1,groupWord P hv y.2.2]

theorem portLaw (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t B n : ℕ)
    (outer : ROM.Word) (y : (rel P hv).Y) (s : ROM.State)
    (hw : (SigmaProtocol.paramsWord (rel P hv) p).length≤n) (hy : ((rel P hv).encY y).length≤n)
    (hl : p.chalLen≤n) (hc : 2^p.chalLen≤P.q)
    (hi : (encodeTuple [outer,stateWord s,label P hv y]).length≤B) :
    ROMProofQueryGame.Simulator.step (stage P hv p t B n).M outer (label P hv y) (stateWord s) =
      (simulated p (implementation P p t) y s ((rel P hv).encY y)).map (fun r => (r.1,stateWord r.2)) := by
  let pw := SigmaProtocol.paramsWord (rel P hv) p
  have first := unpack_run B outer (stateWord s) _ _ _ hi
  have second := nest_run _ pw _ _ _ _ (pure_fits _ _ _ first)
  have last := ThresholdGSShareProofMachine.portLaw P hv p t _ n y s hw hy hl hc (pure_fits _ _ _ second)
  unfold ROMProofQueryGame.Simulator.step at last ⊢
  unfold stage chain
  unfold label
  dsimp only
  rw [ShamirRoot.followed _ _ _ _ first,ShamirRoot.followed _ _ _ _ second]
  exact last

theorem loss (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t B n : ℕ)
    (outer : ROM.Word) (b a : ZMod P.q) (s : ROM.State)
    (hw : (SigmaProtocol.paramsWord (rel P hv) p).length≤n)
    (hy : ((rel P hv).encY (ThresholdGSChaumPedersenLoss.statement b a)).length≤n)
    (hl : p.chalLen≤n) (hc : 2^p.chalLen≤P.q) (ht : P.q*2^p.secBits≤2^t)
    (hi : (encodeTuple [outer,stateWord s,label P hv (ThresholdGSChaumPedersenLoss.statement b a)]).length≤B) :
    let y : (rel P hv).Y := ThresholdGSChaumPedersenLoss.statement b a
    Probability.CloseTo ((real p (implementation P p t) ⟨FiatShamirROMChaumPedersen.capacity P,p.chalLen⟩ a y s ((rel P hv).encY y)).map
        (fun r => (r.1,stateWord r.2)))
      (ROMProofQueryGame.Simulator.step (stage P hv p t B n).M outer (label P hv y) (stateWord s))
      (s.table.length*FiatShamirROMChaumPedersen.atom P.q t+((2:ℝ≥0∞)^p.secBits)⁻¹) := by
  intro y
  rw [portLaw P hv p t B n outer y s hw hy hl hc hi]
  exact (ThresholdGSChaumPedersenLoss.one P hv p t hc ht b a s).map _

end Foundations.ThresholdGSFlatProofPort
