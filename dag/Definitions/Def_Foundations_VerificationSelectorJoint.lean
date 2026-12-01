import Definitions.Def_Foundations_VerificationSelectorFamily

/-! Coupling the private reverse journal with the external signing oracle's chronological log. -/
namespace Foundations.VerificationSelectorJoint
open SigabaNeo Cslib
open VerificationReplay (W Signed)
open VerificationCapture (Cursor wire)
open VerificationSelectorFamily (host)
open VerificationSelectorState (State signNext verifyNext)
open VerificationSigningGate (mark allowed)
open VerificationSigningPacket (dest reply dummy)
open VerificationSelectorExit (value)
def pack (s : State) : State × Signed := ((s.1,s.2.reverse),s.2)
def view (s : State) : VerificationCaptureGame.St := (wire s.1,s.2)

noncomputable def action (p : MAC.Params) (I : Impl MAC.sig) (k : W) (q : Fin 2 × W) (s : State) : PMF (W × State) :=
  let v := VerificationCapture.step s.1 (decide (q.1=MAC.signOp)) q.2
  if SigabaNeo.Tape.hd (wire v) then PMF.pure ([],v,s.2)
  else if q.1=MAC.signOp then (MAC.signOracle p I k (0,q.2) s.2).map fun z => (z.1,v,z.2)
  else PMF.pure (if VerificationSelector.fresh p q.2 s.2 then encBit false else [],v,s.2)
theorem action_view (p : MAC.Params) (I : Impl MAC.sig) (k : W) (q : Fin 2 × W) (s : State) :
    VerificationCaptureGame.oracle p I k q (view s)=
      (action p I k q s).map fun z => (z.1,view z.2) := by
  rw [view,VerificationCaptureGame.next]
  simp only [VerificationCaptureGame.route,action,view]
  split <;> simp_all only [PMF.pure_map] <;> split <;> simp [PMF.map_comp,Function.comp_def]

theorem fresh_reverse (p : MAC.Params) (q : W) (s : Signed) :
    VerificationSelector.fresh p q s.reverse=VerificationSelector.fresh p q s := by
  unfold VerificationSelector.fresh
  split <;> simp

noncomputable def ports (p : MAC.Params) (I : Impl MAC.sig) (k : W) (R : ℕ) :=
  ThresholdOracleDriver.oracle (fun _ (s : State) => PMF.pure s) (action p I k)
    (fun _ s => PMF.pure ((value s.1).take R,s))
theorem dataPort (p : MAC.Params) (I : Impl MAC.sig) (k : W) (R : ℕ) (i : Fin 2) (w : W) (s : State) :
    ports p I k R (i.castSucc.castSucc,w) s=action p I k (i,w) s := by simp only [ports,ThresholdOracleDriver.oracle,Fin.lastCases_castSucc,Fin.lastCases_last,PMF.pure_map]
theorem exitPort (p : MAC.Params) (I : Impl MAC.sig) (k : W) (R : ℕ) (w : W) (s : State) :
    ports p I k R ((Fin.last 2).castSucc,w) s=PMF.pure ((value s.1).take R,s) := by simp only [ports,ThresholdOracleDriver.oracle,Fin.lastCases_castSucc,Fin.lastCases_last,PMF.pure_map]
theorem initPort (p : MAC.Params) (I : Impl MAC.sig) (k : W) (R : ℕ) (w : W) (s : State) :
    ports p I k R (Fin.last 3,w) s=PMF.pure ([],s) := by simp only [ports,ThresholdOracleDriver.oracle,Fin.lastCases_castSucc,Fin.lastCases_last,PMF.pure_map]
theorem coupled (p : MAC.Params) (I : Impl MAC.sig) (k : W) (R : ℕ) (q : Fin 4 × W) (s : State) :
    host (MAC.signOracle p I k) p R q (pack s)=((ports p I k R) q s).map (fun z => (z.1,pack z.2)) := by
  obtain ⟨o,w⟩ := q
  obtain ⟨v,log⟩ := s
  have inv := VerificationSigningPacket.invalid p
  fin_cases o
  · change host _ p R (0,w) (pack (v,log))=(ports p I k R (0,w) (v,log)).map _
    rw [show ports p I k R (0,w) (v,log)=_ from dataPort p I k R 0 w (v,log)]
    cases v with
    | closed z =>
      simp (config:={decide:=true}) [host,pack,ports,ThresholdOracleDriver.oracle,action,signNext,
        dest,reply,allowed,VerificationCapture.step,wire,SigabaNeo.Tape.hd,MAC.signOracle,inv,MAC.signOp]
    | live i =>
      cases i with
      | zero =>
        simp (config:={decide:=true}) [host,pack,ports,ThresholdOracleDriver.oracle,action,signNext,
          dest,reply,allowed,VerificationCapture.step,wire,SigabaNeo.Tape.hd,MAC.signOracle,inv,MAC.signOp]
      | succ i =>
        by_cases yes : MAC.IsMsg p w <;> have raw : (w.length∈p.msgLens) ↔ MAC.IsMsg p w := Iff.rfl <;>
          simp (config:={decide:=true}) [host,pack,ports,ThresholdOracleDriver.oracle,action,signNext,
            dest,reply,allowed,mark,raw,yes,VerificationCapture.step,wire,SigabaNeo.Tape.hd,MAC.signOracle,inv,
            MAC.signOp,PMF.map_comp,Function.comp_def]
  · change host _ p R (1,w) (pack (v,log))=(ports p I k R (1,w) (v,log)).map _
    rw [show ports p I k R (1,w) (v,log)=_ from dataPort p I k R 1 w (v,log)]
    cases v with
    | closed =>
      simp (config:={decide:=true}) [host,pack,ports,ThresholdOracleDriver.oracle,action,verifyNext,
        VerificationCapture.step,wire,SigabaNeo.Tape.hd,VerificationSelectedPort.answer,MAC.signOp]
    | live i =>
      cases i <;> simp (config:={decide:=true}) [host,pack,ports,ThresholdOracleDriver.oracle,action,verifyNext,
        VerificationCapture.step,wire,SigabaNeo.Tape.hd,VerificationSelectedPort.answer,fresh_reverse,MAC.signOp]
  · change host _ p R (2,w) (pack (v,log))=(ports p I k R (2,w) (v,log)).map _
    rw [show ports p I k R (2,w) (v,log)=_ from exitPort p I k R w (v,log)];simp (config:={decide:=true}) [host,pack]
  · change host _ p R (3,w) (pack (v,log))=(ports p I k R (3,w) (v,log)).map _
    rw [show ports p I k R (3,w) (v,log)=_ from initPort p I k R w (v,log)];simp (config:={decide:=true}) [host,pack]
end Foundations.VerificationSelectorJoint
