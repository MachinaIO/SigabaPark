import Definitions.Def_Foundations_ThresholdGSChaumPedersenLoss
import Definitions.Def_Foundations_ThresholdGSProofChallengeTape

/-! # Joint challenge and raw Chaum–Pedersen share-proof sample
The finite tape draws a challenge, runs the concrete two-exponent simulator
on the statement, and retains that same challenge for table programming. -/
set_option maxRecDepth 8192
namespace Foundations.ThresholdGSShareProofSampler
open SigabaNeo Cslib ROM DLog ChaumPedersen SigmaProtocol FiatShamirROMProgramming
variable (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ)

noncomputable def samples (y : (rel P hv).Y) : PMF ((Word × Word) × Word) :=
  (uniformWord p.chalLen).bind fun c => (simulate p (implementation P p t) y c).map (·,c)

def pack (r : (Word × Word) × Word) := encodeTuple [encodeTuple [r.1.1,r.1.2],r.2]

private theorem joint (M : Machine) (w y : Word) (n ell : ℕ) (hw : w.length≤n) (hy : y.length≤n) (hl : ell≤n) :
    (ThresholdGSProofChallengeTape.sampler M n ell).run (encodeTuple [w,y]) =
    (uniformWord ell).bind fun c => (M.run (encodeTuple [w,y,c])).map (fun raw => encodeTuple [raw,c]) := by
  rw [ThresholdGSProofChallengeTape.sampler,Machine.run_andThenLin,ThresholdGSProofChallengeTape.prepare n _ _ _ hw hy hl,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro c h
  have len := BitString.length_of_mem_support_uniformList h
  have fit : (ThresholdGSProofChallengeTape.arg w y c).length≤ThresholdGSProofChallengeTape.room n := by
    simp [ThresholdGSProofChallengeTape.arg,ThresholdGSProofChallengeTape.room,encodeTuple,Turing.MultiTapeTM.length_frame];omega
  have args : ThresholdGSProofChallengeTape.arg w y c =
      Turing.MultiTapeTM.frame (encodeTuple [w,y,c]) ++ encodeTuple [c] :=
    SigabaNeo.Tape.Prog.encodeTuple_cons .. 
  simp only [Function.comp_apply]
  rw [args] at fit ⊢
  rw [Carry.run_onFirst M _ _ _ fit]
  apply Probability.PMF.map_congr_on_support
  intro raw _
  exact (SigabaNeo.Tape.Prog.encodeTuple_cons raw [c]).symm

theorem law (y : (rel P hv).Y) (n : ℕ) (hw : (SigmaProtocol.paramsWord (rel P hv) p).length≤n)
    (hy : ((rel P hv).encY y).length≤n) (hl : p.chalLen≤n) (hc : 2^p.chalLen≤P.q) :
    (ThresholdGSProofChallengeTape.sampler ((implementation P p t).machine Alg.simulate) n p.chalLen).run
      (encodeTuple [SigmaProtocol.paramsWord (rel P hv) p,(rel P hv).encY y]) = (samples P hv p t y).map pack := by
  letI := Schnorr.fact_q hv
  rw [joint _ _ _ _ _ hw hy hl,samples,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro c h
  have len := BitString.length_of_mem_support_uniformList h
  have physical := Sim.run_simulate (P:=P) p hv t y c len
  have semantic := (laws P p t hv hc).simulate y c len
  rw [semantic,PMF.map_comp,PMF.map_comp]
  exact congrArg (fun μ : PMF Word => μ.map (fun raw => encodeTuple [raw,c])) physical |>.trans (PMF.map_comp ..)

theorem post (y : (rel P hv).Y) (s : ROM.State) :
    (samples P hv p t y).map (fun r => result s ((rel P hv).encY y) r.1 r.2) =
      simulated p (implementation P p t) y s ((rel P hv).encY y) := by
  simp [samples,simulated,PMF.map_bind,PMF.map_comp,Function.comp_def]

end Foundations.ThresholdGSShareProofSampler
