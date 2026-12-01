import Definitions.Def_Foundations_ThresholdGSOracleCost
import Definitions.Def_Foundations_PrimeShamirTapePrivacy

/-! The simulator's initial view in Theorem 22.7. Given the ordinary public
key, the clocked machine samples a Shamir tail with bounded fair coins,
evaluates the corrupt shares at zero, and interpolates every verification key.
The published packet contains the verification keys, corrupt shares (in the
specified enumeration), and the ordinary public key. -/
namespace Foundations.ThresholdGSInternalSetup
open SigabaNeo Turing Cslib SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot
open ThresholdElGamalFull Cslib.Crypto.Protocols.SecretSharing PrimeShamirTapeSchemes
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)

def sampleRows := fun i : Fin m => shamirRow p (num i).val
def firstInput (b : ℕ) := tuple [.literal (toBits b 0),.reg 0]
def vectorInput (w : ℕ) (g : (ZMod P)ˣ) := tuple [.literal (toBits w P),
  .literal (ThresholdRSAUnitTape.word w g),.reg 1,.reg 0]
noncomputable def machine (w b t : ℕ) (g : (ZMod P)ˣ) :=
  let sh := sharing b t (sampleRows p L num)
  let vec := ThresholdGSFlatVector.machine p L num w b
  ((route [w] (firstInput b)).M.andThenLin (Carry.onFirst sh (bytes [b,w]))).andThenLin
    (save [b*m,w] (vectorInput w g) ⟨vec,vec.cost,le_rfl⟩).M

noncomputable def initial (w b : ℕ) (g pk : (ZMod P)ˣ) (ys : L → ZMod q) :=
  encodeTuple [encodeTuple ((List.finRange N).map fun i =>
    ThresholdRSAUnitTape.word w (publicShares p L g pk ys i)),pack b (ys ∘ num),ThresholdRSAUnitTape.word w pk]

theorem run (w b t : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (g pk : (ZMod P)ˣ) (hg : g^q=1) :
    (machine p L num w b t g).run (encodeTuple [ThresholdRSAUnitTape.word w pk]) =
      (LinearSigma.draws q t p.threshold).map (fun r => initial p L num w b g pk (fun j => Shamir.share p r 0 j)) := by
  let k := ThresholdRSAUnitTape.word w pk
  let z := toBits b 0
  let sh := sharing b t (sampleRows p L num)
  have init := route_run [w] (firstInput b) [k] (by simp [k,ThresholdRSAUnitTape.word])
  have split : (route [w] (firstInput b)).M.run (encodeTuple [k])=PMF.pure (MultiTapeTM.frame z++encodeTuple [k]) := by
    simpa [firstInput,RSAHashWires.eval,z,SigabaNeo.Tape.Prog.encodeTuple_cons] using init
  have draw : sh.run z=(LinearSigma.draws q t p.threshold).map (fun r =>
      pack b (fun i => Shamir.share p r 0 (num i))) := by
    simpa [sh,z,sampleRows,shamir_eval] using sharing_law hb t (sampleRows p L num) (0 : ZMod q)
  change (machine p L num w b t g).run (encodeTuple [k])=_
  rw [machine,Machine.run_andThenLin,Machine.run_andThenLin,split,PMF.pure_bind,
    Carry.run_onFirst _ _ _ _ (by simp [MultiTapeTM.length_frame,k,z,GGM.length_encodeTuple',bytes,ThresholdRSAUnitTape.word];omega)]
  change (((sh.run z).map _).bind _)=_
  rw [draw,PMF.map_comp,PMF.bind_map]
  conv_rhs => rw [←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext r
  let ys : L → ZMod q := fun j => Shamir.share p r 0 j
  let ws := [pack b (ys ∘ num),k]
  have lens : ws.map List.length=[b*m,w] := by simp [ws,k,ThresholdRSAUnitTape.word]
  have va := ThresholdGSFlatVector.law p L num w b hw hn hb g pk hg ys
  have arg : RSAHashWires.eval id (encodeTuple ws) ws (vectorInput w g)=ThresholdGSResponsePort.input L num w b g pk ys := by
    simp [ws,k,vectorInput,ThresholdGSResponsePort.input,RSAHashWires.eval]
  exact save_run _ _ _ ws _ lens (arg ▸ va)

end Foundations.ThresholdGSInternalSetup
