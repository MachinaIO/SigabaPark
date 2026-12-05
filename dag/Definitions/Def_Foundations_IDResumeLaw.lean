import Definitions.Def_Foundations_IDResumeCircuit
/-! # Execution of the compiled saved-state transition
The verdict is used only for a well-formed finish of a pending slot. All
operations consume exactly one transcript position, including malformed
requests. -/
namespace Foundations.IDResumeLaw
open SigabaNeo Cslib Turing.MultiTapeTM IDHostCircuit IDNormalSlot IDResumeCircuit IDResumeRegisters
open SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM
open IDRequestRoute (Arg input slot)
def ValidBit {r h : ℕ} (g : W → W → W → Prop) (ss : Fin r → Slot h) (q : W) (hit : Bool) : Prop :=
  ∀ j m t c z, IDRepeatedHost.readSlot q=some (j,m) → ss j=.pending t c →
    SchnorrID.finZ m=some z → (hit=true ↔ g t (List.ofFn c) z)
theorem localEq {h : ℕ} (g : W → W → W → Prop) (st : Slot h) (q : W) (c : IDNamedFork.C h) (hit : Bool)
    (H : ∀ t d z,st=.pending t d → SchnorrID.finZ q=some z → (hit=true ↔ g t (List.ofFn d) z)) :
    IDSlotTransition.transfer false st q c hit=finish g st q := by
  cases st with
  | unused | closed => rfl
  | pending t d =>
    cases e : SchnorrID.finZ q with
    | none => simp [IDSlotTransition.transfer,finish,e]
    | some z =>
      have ok := H t d z rfl e
      cases hit <;> simp_all [IDSlotTransition.transfer,finish,encBit]
theorem localValue {h : ℕ} {I : Type} {z : I → ℕ} {a : Input I z} (u : Wire a)
    (opening : Bool) (st : Slot h) (q : W) (c : IDNamedFork.C h) (hit : Bool) (i : I) (x : a.D i)
    (hu : u.value i x=IDSlotTransition.inp st q (List.ofFn c) hit) :
    (applyRaw u (IDSlotTransition.gate opening)).value i x=
      let o := IDSlotTransition.transfer opening st q c hit
      encodeTuple [o.1,slot o.2] := by
  let N := (u.gate i).bound
  have length := u.fits i x
  rw [hu] at length
  have e := IDSlotTransition.execution opening st q c hit N length
  let raw : IDNativeOutput.raw.D N := ⟨u.value i x,u.fits i x⟩
  have d := (IDSlotTransition.gate opening).run N raw
  change _ = PMF.pure ((applyRaw u (IDSlotTransition.gate opening)).value i x) at d
  apply eqPure (d.symm.trans _)
  simpa only [IDNativeOutput.raw,raw,hu] using e
theorem decoded {I : Type} {z : I → ℕ} {a : Input I z} (r : I → ℕ) (hr : MerkleBounds.Poly z r)
    (u : Wire a) (i : I) (x : a.D i) :
    (IDSlotDecode.decode r hr u).value i x = (if (IDRepeatedHost.readSlot (r:=r i) (u.value i x)).isSome then u.value i x else []) := by
  apply eqPure (((IDSlotDecode.decode r hr u).run i x).symm.trans (IDSlotDecode.execution r hr u i x))
end Foundations.IDResumeLaw
