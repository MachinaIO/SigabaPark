import Definitions.Def_Foundations_FSDDHMachine

/-! # Real and ideal DDH experiments for the compiled ElGamal challenge driver
The same pair of native stages obtains the messages and resumes the test in
both worlds. A truly random third group element erases the choice of message
from the complete continuation law. -/
namespace Foundations.FSDDHExperiment
open Cslib SigabaNeo ROM DLog SigabaNeo.Lattices.Algo NumberKit RSAHashStages RSAHashWires ShamirRoot GQTape FSDDHMachine
variable (P : ZpParams) (z : ℕ) (M D : Machine) (messages : Messages P)

theorem execution (hv : P.Valid) (ready : Ready P M messages) (fits : Fits P z messages) (b : Bool) (a v c : ℕ) :
    ((driver P z b M D).M.run (P.elt a++P.elt v++P.elt c)).map (fun w => decide (w=[true])) =
      FSElGamalDDH.test P messages (next P D) b (P.elt a++P.elt v++P.elt c) := by
  rw [FSElGamalDDH.parse,driver,followed _ _ _ _ (parsed P a v c)]
  have src := save_law [P.width,P.width,P.width] (.reg 0) (SigmaParallel.stage M)
    [P.elt a,P.elt v,P.elt c] (by simp [DH.length_elt])
  change (save [P.width,P.width,P.width] (.reg 0) (SigmaParallel.stage M)).M.run _=(M.run (P.elt a)).map _ at src
  rw [ready a,PMF.map_comp] at src
  rw [seq,Machine.run_andThenLin,src,PMF.bind_map,PMF.map_bind,FSElGamalDDH.run]
  apply Probability.PMF.bind_congr_on_support
  rintro ⟨s,m,n⟩ mem
  have hs := fits a (s,m,n) mem
  have gl (d : ℕ) : (Schnorr.grp P d).length=P.width := by rw [SchnorrM.SchnorrImpl.grp_eq];simp
  let w := packet P s m n
  let ws := [w,P.elt a,P.elt v,P.elt c]
  let hval : ZMod P.p := ((if b then n.val else m.val : ℕ)*(val (P.elt c) : ZMod P.p))
  have lengths : ws.map List.length=widths P.width z := by simp [ws,w,widths,packet,hs,gl,DH.length_elt,Nat.add_assoc]
  have saved := save_run (widths P.width z) (args P z b) (arithmetic P.width) ws
    (encodeTuple [Schnorr.grp P hval.val]) lengths (masked P z b hv s hs m n a v c)
  change ((seq _ _).M.run (encodeTuple ws)).map _=next P D s (P.elt a) (P.elt v) hval
  rw [followed _ _ _ _ saved]
  let wire := encodeTuple [Schnorr.grp P hval.val]
  have sz : wire.length=2*P.width+1 := by simp [wire,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,gl]
  have last := route_run ((2*P.width+1)::widths P.width z) (endArgs P.width z) (wire::ws) (by simp [sz,lengths])
  have state : w.take z=s := by simp [w,packet,List.append_assoc,List.take_left' hs]
  have pay : RSAHashWires.payload false P.width wire=Schnorr.grp P hval.val := by
    have le := payload_frame (Schnorr.grp P hval.val) []
    simpa [wire,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,gl,frame_id] using le
  have endLaw : (route ((2*P.width+1)::widths P.width z) (endArgs P.width z)).M.run (encodeTuple (wire::ws)) =
      PMF.pure (output P s (P.elt a) (P.elt v) hval) := by
    simpa [endArgs,eval,ws,output,state,pay] using last
  rw [followed _ _ _ _ endLaw]
  rfl

noncomputable def decision (P : ZpParams) (z : ℕ) (M D : Machine) (b : Bool) (law : PMF W) :=
  law.bind fun input => ((driver P z b M D).M.run input).map (fun w => decide (w=[true]))

theorem real (hv : P.Valid) (ready : Ready P M messages) (fits : Fits P z messages) (b : Bool) :
    decision P z M D b P.desc.ddhReal=FSElGamalDDH.real P messages (next P D) b := by
  rw [← FSElGamalDDH.real_eq];unfold decision
  apply Probability.PMF.bind_congr_on_support
  intro raw mem
  change raw ∈ (P.desc.expLaw.bind fun a => P.desc.expLaw.bind fun v => PMF.pure (P.elt a++P.elt v++P.elt (a*v%P.q))).support at mem
  obtain ⟨a,_,h1⟩ := (PMF.mem_support_bind_iff ..).mp mem
  obtain ⟨v,_,e⟩ := (PMF.mem_support_bind_iff ..).mp h1
  exact (PMF.mem_support_pure_iff ..).mp e ▸ execution P z M D messages hv ready fits b a v _

theorem ideal (hv : P.Valid) (ready : Ready P M messages) (fits : Fits P z messages) (b : Bool) :
    decision P z M D b P.desc.ddhIdeal=P.desc.ddhIdeal.bind (FSElGamalDDH.test P messages (next P D) b) := by
  unfold decision;apply Probability.PMF.bind_congr_on_support
  intro raw mem
  change raw ∈ (P.desc.expLaw.bind fun a => P.desc.expLaw.bind fun v => P.desc.expLaw.bind fun c =>
    PMF.pure (P.elt a++P.elt v++P.elt c)).support at mem
  obtain ⟨a,_,h1⟩ := (PMF.mem_support_bind_iff ..).mp mem
  obtain ⟨v,_,h2⟩ := (PMF.mem_support_bind_iff ..).mp h1
  obtain ⟨c,_,e⟩ := (PMF.mem_support_bind_iff ..).mp h2
  exact (PMF.mem_support_pure_iff ..).mp e ▸ execution P z M D messages hv ready fits b a v c

theorem erased (hv : P.Valid) (ready : Ready P M messages) (fits : Fits P z messages) :
    decision P z M D false P.desc.ddhIdeal=decision P z M D true P.desc.ddhIdeal := by
  rw [ideal P z M D messages hv ready fits,ideal P z M D messages hv ready fits]
  exact FSElGamalDDH.erased P messages _ hv
end Foundations.FSDDHExperiment
