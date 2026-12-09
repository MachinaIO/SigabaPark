import Definitions.Def_Foundations_BonehFranklinFreeze
import Definitions.Def_Foundations_BonehFranklinNativeGuess
import Definitions.Def_Foundations_BLSReferenceBound
import Definitions.Def_Foundations_Pairing_Target

/-! # Real DBDH experiment for the online guessed Boneh–Franklin simulator
The simulator consumes only the DBDH ticket and its own cache. The honest
proof first completes all aborted paths, then moves the one encryption
header draw to DBDH setup. Its terminal legal-event probability is exactly
the native privacy event probability divided by the index budget.
-/
namespace Foundations.BonehFranklin.RealGuess
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
open CompletedPorts (S)

def twistLaw (P : CP) := ∀ u v : S P, P.val.smul2 u.val (P.val.smul2 v.val P.val.gen2) =
  P.val.smul2 (u.val*v.val%P.val.q) P.val.gen2

noncomputable def real (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3) :=
  (Probability.PMF.uniformOfFintype (Fin (A.time+1))).bind fun j =>
    (BLSGroupROM.uniformScalar P).bind fun a => (BLSGroupROM.uniformScalar P).bind fun β =>
      (BLSGroupROM.uniformScalar P).bind fun ρ =>
        experiment P p C (ticket P a β ρ (a.val*β.val*ρ.val%P.val.q)) j.val b A

theorem conditional (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (idx : ℕ) (a β : S P) (tw : twistLaw P) :
    StoppedEvent.stopped P p C idx b β (P.val.smul2 a.val P.val.gen2) a.val A =
      (BLSGroupROM.uniformScalar P).bind fun ρ =>
        experiment P p C (ticket P a β ρ (a.val*β.val*ρ.val%P.val.q)) idx b A := by
  let u := P.val.smul2 a.val P.val.gen2
  let h := P.val.g1 β.val
  let key := fun r : S P => NativePorts.refKey P a.val β (some r)
  let enc := fun (ρ : S P) m => NativePorts.cipherAt P C u ρ.val h m
  have late : NativePorts.refEnc P C u β none=fun m => (BLSGroupROM.uniformScalar P).bind fun ρ => enc ρ m := by
    funext m
    rw [NativePorts.refEnc,BLSReference.scalar_law P,PMF.bind_map];rfl
  unfold StoppedEvent.stopped
  change A.runWith (dispatch P p (NativePorts.pointTicket P β) key (NativePorts.refEnc P C u β none) idx b) _ {}=_
  rw [late,Freeze.adaptive P p _ key idx b enc]
  congr 1;funext ρ
  have per (n : ℕ) : P.val.pow P.val.gtGen n=P.val.pow P.val.gtGen (n%P.val.q) :=
    (Pairing.Target.powers_eq_iff P.val P.property.1 ..).mpr (by simp)
  rw [adaptive_real P p C A a β ρ idx b tw per]
  have e : point P (NativePorts.pointTicket P β)=point P (ticket P a β ρ (a.val*β.val*ρ.val%P.val.q)) := by
    funext v;cases v <;> rfl
  unfold dispatch
  rw [e]
  rfl

theorem event (P : CP) (p : IBE.Params) (C : Components) (b : Bool) (A : Machine 3)
    (tw : twistLaw P) (E : StoppedEvent.Summary → Prop)
    (legal : ∀ t, E t → ∃ i, StoppedEvent.selected b t=some i) :
    prob (real P p C b A) (fun z => z.2.stopped=false ∧ E (StoppedEvent.view z)) =
      prob (privacyExp P.val p C b A) (fun t => E (StoppedEvent.nativeView t)) / (A.time+1 : ℕ) := by
  rw [←NativeGuess.event P p C b A E legal]
  apply congrArg (fun D => prob D _)
  unfold NativeGuess.game real setup
  simp only [BLSReference.scalar_law P,PMF.bind_map,PMF.map_comp,Function.comp_def,conditional P p C b A _ _ _ tw]
end Foundations.BonehFranklin.RealGuess
