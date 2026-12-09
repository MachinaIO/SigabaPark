import Definitions.Def_Foundations_FDHNativeSecurity
import Definitions.Def_Foundations_RSAFDHSigningCost

/-! # Total cost of the native full-domain signature implementation
One polynomial covers the descriptions and clocks of key generation, signing,
and deterministic verification together, including both ROM wrappers. -/
namespace Foundations.FDHSignatureCost
noncomputable section
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM MerkleBounds IDHostCircuit GGMHM GlueP
open FDHSignatureImplementation
structure Data where
  h : ROM.Params
  p : Signature.Params
  tp : TDF.Params
  t : SigabaNeo.Impl TDF.sig
def width (a : Data) := (Signature.paramsWord a.p).length+(TDF.paramsWord a.tp).length+
  (a.t.machine TDF.Alg.keyGen).cost+(a.t.machine TDF.Alg.eval).cost+(a.t.machine TDF.Alg.invert).cost+a.h.maxInput+a.h.outLen
abbrev C := Poly width
local macro "polys" : tactic => `(tactic| repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow)
private theorem comp {I : Type} {W f : I → ℕ} (g : Data → I) (h : Poly W f) (w : C (W ∘ g)) : C (f ∘ g) := by
  obtain ⟨K,d,hh⟩ := h
  exact ((const K).mul ((w.add (const 1)).pow d)).of_le (fun a => hh (g a))
private theorem T : C (fun a => cap a.h a.p a.t) := by
  apply ((const 2).mul (linear (z := width) (f := fun a => (Signature.paramsWord a.p).length+
    (a.t.machine TDF.Alg.keyGen).time+a.h.maxInput+a.h.outLen) ?_)).add (const 4)
  intro a;have := (a.t.machine TDF.Alg.keyGen).time_le_cost;dsimp [width];omega
private theorem w : C (fun a => a.h.outLen) := linear (by intro a;dsimp [width];omega)
private theorem tpw : C (fun a => (TDF.paramsWord a.tp).length) := linear (by intro a;dsimp [width];omega)
private theorem clock {n} (M : Data → Machine n) (h : C (fun a => (M a).cost)) : C (fun a => (M a).time) :=
  h.of_le (fun a => by unfold Machine.cost;omega)
private theorem query {n} (M : Data → Machine n) (N : Data → ℕ) (mc : C (fun a => (M a).cost)) (nc : C N) :
    C (fun a => (OutQ.outQuery (ThresholdOracleClock.machine (M a)) (N a)).cost) := by
  have tm := clock M mc
  have raw := (((const 2).mul ((tm.add (const 2)).pow 2)).mul mc).of_le (fun a => ThresholdOracleClock.cost (M a))
  apply Poly.of_le _ (fun a : Data => OutQ.cost_outQuery_le _ _)
  polys
private theorem rangeSum (n : ℕ) : ((List.range n).map (·+11)).sum≤n*(n+11) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero];nlinarith
private theorem scalar (A : Data → Machine 1) (P : Data → Machine) (r : Data → ℕ) (g : Wire FDHRuntimeWires.input)
    (ac : C (fun a => (A a).cost)) (pc : C (fun a => (P a).cost)) (rc : C r) :
    C (fun a => (SaltedSignatureReducer.machine (A a) (g.gate (SaltedSignatureReducer.driver (A a) (P a)).time).M
      (P a) (List.range (r a)) a.h.outLen).cost) := by
  let D := fun a => SaltedSignatureReducer.driver (A a) (P a)
  have dc : C (fun a => (D a).cost) := query A _ ac (clock P pc)
  have dt := clock D dc
  have gc := comp (fun a => (D a).time) g.cost dt
  have mc := gc.of_le (fun a => (g.gate (D a).time).cost)
  have sum := (rc.mul (rc.add (const 11))).of_le (fun a => rangeSum (r a))
  have ww := w
  apply Poly.of_le _ (fun a : Data => SaltedReducerCost.aggregate (A a) _ (P a) (List.range (r a)) a.h.outLen)
  unfold SaltedReducerCost.scale SaltedReducerCost.tapeCharge SaltedReducerCost.paddedCharge SaltedHandlerCost.states SaltedHandlerCost.count SaltedHandlerCost.clock
  polys
private theorem liftKey (M : Machine) : (ReceiverDHReduction.machine M).cost≤10*M.cost := by
  let D := 6*M.states*3^M.tapes
  change M.time+D*3*(4+4*M.tapes+4+1+Nat.size M.states)≤10*(M.time+D*1*(4+4*M.tapes+0+0+Nat.size M.states))
  nlinarith [Nat.zero_le (D*M.tapes),Nat.zero_le (D*Nat.size M.states)]
private theorem liftPoly (M : Data → Machine) (m : C (fun a => (M a).cost)) :
    C (fun a => (ReceiverDHReduction.machine (M a)).cost) :=
  ((const 10).mul m).of_le (fun a => liftKey (M a))
private theorem gateCost {I : Type} {Z : I → ℕ} {u : Input I Z} (v : Wire u) (g : Data → I)
    (b : C (Z ∘ g)) : C (fun a => (v.gate (g a)).M.cost) :=
  (comp g v.cost b).of_le (fun a => (v.gate (g a)).cost)
private theorem keySize : C (fun a => FDHRuntimeInit.width (FDHSignatureKeys.args a.p a.tp)) := by
  have sp : C (fun a => (Signature.paramsWord a.p).length) := linear (by intro a;dsimp [width];omega)
  apply ((tpw.add (const 0)).add (((const 2).mul sp).add (const 1))).of_le
  intro a
  simp [FDHSignatureKeys.args,FDHRuntimeInit.width,GGM.length_encodeTuple']
private theorem keyFirst :
    C (fun a => (FDHSignatureKeys.prep.gate (FDHSignatureKeys.args a.p a.tp)).M.cost) :=
  gateCost FDHSignatureKeys.prep (fun a => FDHSignatureKeys.args a.p a.tp) keySize
private theorem chainLift (F G : Data → Machine) (fc : C (fun a => (F a).cost)) (gc : C (fun a => (G a).cost)) :
    C (fun a => (ReceiverDHReduction.machine ((F a).andThenLin (G a))).cost) :=
  liftPoly (fun a => (F a).andThenLin (G a))
    (GenericThresholdSig.KeyGenTape.seqCost (z := width) (M := F) (Q := G) fc gc)
private theorem key : C (fun a => (FDHSignatureKeys.machine a.p a.tp a.t).cost) := by
  unfold FDHSignatureKeys.machine
  exact chainLift (fun a => (FDHSignatureKeys.prep.gate (FDHSignatureKeys.args a.p a.tp)).M)
    (fun a => a.t.machine TDF.Alg.keyGen) keyFirst (linear (by intro a;dsimp [width];omega))
private theorem stage (g : Wire FDHRuntimeInit.input) (B : Data → ℕ) (b : C B) :
    C (fun a => (g.gate ⟨TDF.paramsWord a.tp,0,B a⟩).bound) := by
  exact comp (fun a => FDHRuntimeInit.Args.mk (TDF.paramsWord a.tp) 0 (B a)) g.cost ((tpw.add (const 0)).add b)
private theorem sign : C (fun a => (FDHNativeSignature.signer a.tp a.t (cap a.h a.p a.t) a.h.outLen).cost) := by
  let t := fun a : Data => cap a.h a.p a.t
  let P := fun a : Data => FDHNativeSignature.post a.tp a.t (t a) a.h.outLen
  have tc := T
  have wc := w
  have b := stage FDHNativeSignature.invertInput (fun a => 2*(t a+a.h.outLen)+2) (by polys)
  have inv : C (fun a => (a.t.machine TDF.Alg.invert).cost) := linear (by intro a;dsimp [width];omega)
  have pc : C (fun a => (P a).cost) := GenericThresholdSig.KeyGenTape.seqCost (b.of_le (fun a => (FDHNativeSignature.invertInput.gate _).cost)) inv
  have ident := ((const KM).mul ((tc.add (const 2)).pow 2)).of_le (fun a => cost_idM_le (t a))
  exact scalar (fun a => FDHSingleCall.initial (t a) a.h.outLen (t a)) P _ FDHNativeSignature.pick
    (query _ _ ident (by polys)) pc (tc.add (const 1))
private abbrev Tval (a : Data) := cap a.h a.p a.t
private abbrev E (a : Data) := a.t.machine TDF.Alg.eval
private abbrev H (a : Data) := FDHVerifyPost.headM a.tp (E a) a.h.outLen (Tval a)
private abbrev P (a : Data) := FDHVerifyPost.machine a.tp (E a) a.h.outLen (Tval a)
private theorem decodeCost (M : Data → Machine) (mc : C (fun a => (M a).cost)) :
    C (fun a => (HashAuthMachine.decoded (M a)).cost) := by
  have mt := clock M mc
  apply GenericThresholdSig.KeyGenTape.seqCost (M := M)
    (Q := fun a => boundedM (HashAuthMachine.decodeP (M a).time) (M a).time) mc
  apply Poly.of_le _ (fun a : Data => cost_boundedM_le (HashAuthMachine.decodeP (M a).time) (ElGamalM.lf_dec1P ..) (M a).time)
  simp only [HashAuthMachine.decodeP,ElGamalM.pcount_dec1P];polys
private theorem stageBounds : C (fun a => (FDHVerifyPost.stage a.tp a.h.outLen (Tval a)).bound) := by
  exact stage FDHVerifyPost.arrange _ (((const 2).mul ((T.add (const 1)).add w)).add (const 2))
private theorem headCost : C (fun a => (H a).cost) := by
  let aGate := fun a : Data => FDHVerifyPost.stage a.tp a.h.outLen (Tval a)
  have ec : C (fun a => (E a).cost) := linear (by intro a;dsimp [width,E];omega)
  exact GenericThresholdSig.KeyGenTape.seqCost (M := fun a => (aGate a).M)
    (Q := fun a => Carry.onFirst (HashAuthMachine.decoded (E a)) (aGate a).bound)
    (stageBounds.of_le (fun a => (aGate a).cost))
    (GenericThresholdDec.UniformCost.carry (M := fun a => HashAuthMachine.decoded (E a)) (N := fun a => (aGate a).bound) (decodeCost E ec) stageBounds)
private theorem postCost : C (fun a => (P a).cost) := by
  let g := fun a : Data => FDHVerifyPost.Args.mk (Tval a) a.h.outLen (H a).time
  exact GenericThresholdSig.KeyGenTape.seqCost (M := H) (Q := fun a => (FDHVerifyPost.finish.gate (g a)).M)
    headCost (gateCost FDHVerifyPost.finish g ((T.add w).add (clock H headCost)))
private theorem queryCost : C (fun a => (FDHVerificationCall.first (Tval a) a.h.outLen).cost) := by
  have copy : C (fun a => (FDHVerificationCall.copy (Tval a)).cost) :=
    ((const (KM+6*3^42*65*241)).mul (((T.add (const (pcount (.prim (.copy (41 : Fin 42) 0))))).add (const 2)).pow 2)).of_le
      (fun a => cost_boundedM_le (.prim (.copy 41 0)) trivial (Tval a))
  exact query (fun a => FDHVerificationCall.copy (Tval a)) _ copy
    ((((const 2).mul w).add ((const 2).mul (T.add (const 1)))).add (const 2))
private theorem verify : C (fun a => (FDHSingleQueryPin.machine (raw a.h a.p a.tp a.t)).cost) := by
  simp only [FDHSingleQueryPin.cost,raw,FDHVerificationCall.machine]
  exact scalar (fun a => FDHVerificationCall.first (Tval a) a.h.outLen) P (fun a => Tval a+2)
    FDHVerificationCall.route queryCost postCost (T.add (const 2))
private theorem costs (i : Data → ROMSignature.Implementation)
    (hk : C (fun a => ((i a).machine Signature.Alg.keyGen).cost))
    (hs : C (fun a => ((i a).machine Signature.Alg.sign).cost))
    (hv : C (fun a => ((i a).machine Signature.Alg.verify).cost)) :
    C (fun a => ROMSignature.cost (i a)) := hk.add (hs.add (hv.add (const 0)))
private theorem km (a : Data) : (impl a.h a.p a.tp a.t).machine Signature.Alg.keyGen=FDHSignatureKeys.machine a.p a.tp a.t := rfl
private theorem sm (a : Data) : (impl a.h a.p a.tp a.t).machine Signature.Alg.sign=FDHNativeSignature.signer a.tp a.t (cap a.h a.p a.t) a.h.outLen := rfl
private theorem vm (a : Data) : (impl a.h a.p a.tp a.t).machine Signature.Alg.verify=FDHSingleQueryPin.machine (raw a.h a.p a.tp a.t) := rfl
theorem uniform : ∃ K d : ℕ,∀ a : Data,ROMSignature.cost (impl a.h a.p a.tp a.t)≤K*(width a+1)^d := by
  apply costs (fun a => impl a.h a.p a.tp a.t)
  · simp only [km]; exact key
  · simp only [sm]; exact sign
  · simp only [vm]; exact verify
end
end Foundations.FDHSignatureCost
