import Definitions.Def_Foundations_PKE_HybridRoutineFamily
import Definitions.Def_Foundations_PKE_HybridResourceBounds

/-! # Joint polynomial resource certificate for the four hybrid routines -/

namespace Foundations.PKE.HybridRelay
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine ElGamalM EtMR

theorem polyProgSize (P : Instance → Prog 42) (hl : ∀ x, (P x).LoopFree)
    (hc : Poly (fun x => pcount (P x))) : Poly (fun x => (P x).size) :=
  (Poly.mul (polyConst 60) hc).below fun x => ElGamalE.size_le_pcount _ (hl x)

theorem polyProgClock (P : Instance → Prog 42) (hl : ∀ x, (P x).LoopFree)
    (hc : Poly (fun x => pcount (P x))) {B : Instance → ℕ} (hb : Poly B) :
    Poly (fun x => timeBoundT (P x) (fun _ => B x)) :=
  (Poly.mul hc (Poly.add (Poly.mul (polyConst 2) (Poly.add hb hc)) (polyConst 5))).below
    fun x => timeBoundT_le_pcount _ (hl x) _ (fun _ => le_rfl)

noncomputable def encP (x : Instance) := encPrep x.p (W x) (n x) (lim x)
noncomputable def decP (x : Instance) := decPrep (W x) (n x) (lim x)
noncomputable def resultB (x : Instance) := resultCap x.p (W x) (n x) (lim x)
noncomputable def decryptB (x : Instance) := 6 * W x + sysCost x + 4
noncomputable def initB (x : Instance) := 6 * W x + 3

theorem polyEncCount : Poly (fun x => pcount (encP x)) := by
  apply Poly.below _ (fun x => encPrep_count x.p (W x) (n x) (lim x))
  have scan := polyN.mul (((polyConst 8).mul polyW).add (polyConst 9))
  have parse := (scan.add ((polyConst 160).mul polyW)).add ((polyConst 4).mul polyPw)
  exact ((parse.add polyLim).add ((polyConst 2).mul polyTable)).add (polyConst 650)

theorem polyDecCount : Poly (fun x => pcount (decP x)) := by
  apply Poly.below _ (fun x => dec_count (W x) (n x) (lim x))
  have scan := polyN.mul (((polyConst 8).mul polyW).add (polyConst 9))
  exact ((scan.add ((polyConst 21).mul polyW)).add polyLim).add (polyConst 60)

theorem polyPost (i : Fin 42) : Poly (fun x => pcount (postReply (W x) i)) :=
  (Poly.add (Poly.mul (polyConst 44) polyW) (polyConst 106)).below fun x => post_count _ _

theorem polyInitB : Poly initB := Poly.add (Poly.mul (polyConst 6) polyW) (polyConst 3)
theorem polyInputCap : Poly (fun x => inputCap (W x)) := polyInitB
theorem polyDecB : Poly decryptB := Poly.add (Poly.add (Poly.mul (polyConst 6) polyW) polyCost) (polyConst 4)
theorem polyResultB : Poly resultB := Poly.add (Poly.add polyInputCap polyEncCount) polyLim

theorem polyTakeTime {f : Instance → ℕ} (h : Poly f) : Poly (fun x => takeTime (f x)) := by
  unfold takeTime
  exact ((((polyConst 2).mul h).add (polyConst 4)).add (h.add (polyConst 1))).add (polyConst 6)

theorem polyQuery : Poly (fun x => queryTime (W x) (lim x)) := by
  unfold queryTime
  have readWrite := ((polyConst 4).mul polyW).add ((polyConst 2).mul polyLim)
  exact ((readWrite.add (polyConst 6)).add polyLim).add (polyConst 6)

theorem polyWorkTime : Poly (fun x => machTime (M x)) :=
  (Poly.mul (polyConst 30) (Poly.pow polyMachine 2)).below fun x => EtMR.machTime_le _

theorem polyEncTime : Poly (fun x => encTime (M x) x.p (W x) (n x) (lim x)) := by
  have hp := polyProgClock encP (fun _ => encPrep_lf ..) polyEncCount polyInputCap
  have hpost (i : Fin 42) := polyProgClock (fun x => postReply (W x) i)
    (fun _ => postReply_lf ..) (polyPost i) polyResultB
  unfold encTime hostTime localTime
  have host := polyQuery.add (hpost 37)
  have localRun := (polyWorkTime.add (hpost 41)).add (polyConst 2)
  exact ((polyTakeTime polyW).add hp).add ((host.add localRun).add (polyConst 1))

theorem polyDecTime : Poly (fun x => decLimit (W x) (n x) (lim x) (decryptB x)) := by
  have hd := polyProgClock decP (fun _ => decPrep_lf ..) polyDecCount polyDecB
  have hc := polyProgClock (fun _ => SchnorrIDR.fC false) (fun _ => SchnorrIDR.lf_fC false)
    (polyConst _) polyDecB
  unfold decLimit
  exact (hd.add (polyTakeTime polyW)).add ((polyQuery.add hc).add (polyConst 2))

theorem polyInitTime : Poly (fun x => (initRoutine (M x) x.j (L x) (initB x)).time) := by
  apply Poly.below _ (fun x => initRoutine_clock (M x) x.j (L x) (initB x))
  have count := (((polyConst 31).mul (polyL.add (polyConst 2))).add ((polyConst 2).mul polyJ)).add
    (polyConst 70)
  have step := ((polyConst 2).mul (polyInitB.add count)).add (polyConst 5)
  exact (polyTakeTime polyL).add (count.mul step)

theorem polyInitial : Poly (fun x => (stateWord x.j ([],[])).length) := by
  apply (Poly.add (Poly.mul (polyConst 2) polyJ) (polyConst 5)).below
  intro x
  simp [stateWord,schedule,encodeTuple_cons,encodeTuple_nil]
  omega

theorem polyResources : Poly (fun x => resources (routines x.p x.impl x.A x.j)) := by
  have henc := polyProgSize encP (fun _ => encPrep_lf ..) polyEncCount
  have hdec := polyProgSize decP (fun _ => decPrep_lf ..) polyDecCount
  have hpost (i : Fin 42) := polyProgSize (fun x => postReply (W x) i) (fun _ => postReply_lf ..) (polyPost i)
  have hm : Poly (fun x => machStates (M x)) := (Poly.mul (polyConst 20) (Poly.pow polyMachine 2)).below
    fun x => machStates_le _
  apply Poly.below _ (fun x => family_resources x.p x.impl x.A x.j)
  have encStates := ((((((polyConst 2).mul polyW).add (polyConst 25)).add henc).add
    (hpost 37)).add (hpost 41)).add hm
  have decStates := ((((polyConst 2).mul polyW).add (polyConst 24)).add hdec).add
    (polyConst (SchnorrIDR.fC false).size)
  have count := (((polyConst 31).mul (polyL.add (polyConst 2))).add ((polyConst 2).mul polyJ)).add
    (polyConst 70)
  have initStates := (((polyConst 2).mul polyL).add (polyConst 10)).add ((polyConst 60).mul count)
  have states := ((encStates.add decStates).add (polyConst 1)).add initStates
  have clocks := (((states.add polyEncTime).add polyDecTime).add (polyConst 1)).add polyInitTime
  exact (((clocks.add polyTapes).add polyInitial).add polyCost).add (polyConst 1)

end Foundations.PKE.HybridRelay
