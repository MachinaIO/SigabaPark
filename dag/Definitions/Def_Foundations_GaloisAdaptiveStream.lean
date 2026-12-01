import Definitions.Def_Foundations_GaloisRuntimeStream
import Definitions.Def_Foundations_SealedTagOnlineSigning

/-! Inline runtime IV decoding and all counter lookups into each query of a word observer. -/
namespace Foundations.GaloisAdaptiveStream
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open GaloisBlockQueries GaloisVariableCounter GaloisHashedIV GaloisSerializedDigest GaloisConcreteField
open GaloisRuntimeStream (W prepare addresses)
theorem deterministic (B L : ℕ) : (prepare B L).Deterministic := by
  apply Carry.deterministic_andThenLin
  · apply Carry.deterministic_andThenLin
    · exact SealedTagOnlineSigning.parse_det _ _ (GaloisIVScheduleTape.shapes _).2 _ _
    · exact deterministic_boundedM _ (GaloisCounterSchedule.phases _).2 _
  · exact deterministic_boundedM _ (GaloisRuntimeStream.shape _).2 _
noncomputable def relay (B L : ℕ) (A : Machine 1) :=
  SealedTagOnlineSigning.inline (prepare B L) ((L+1)*128) A
noncomputable def machine (B L : ℕ) (A : Machine 1) :=
  ParallelRuntimeVector.machine 128 128 (L+1) (relay B L A)
noncomputable def host (B L : ℕ) (g : W → W) :=
  SealedTagOnlineSigning.oracle (prepare B L) (ParallelRuntimeVector.host (ParallelRuntimeVector.bytes 128 128 g (L+1)))
theorem adaptive (B L : ℕ) (A : Machine 1) (g : W → W) (x : W) :
    (machine B L A).runWith (ParallelRuntimeVector.host g) x ()=A.runWith (host B L g) x () := by
  rw [machine,ParallelRuntimeVector.law]
  apply (SealedTagOnlineSigning.faithful _ (deterministic B L) _ A _ _ x ()).2
  intro q u z hz
  rw [ParallelRuntimeVector.host,PMF.mem_support_pure_iff] at hz
  subst z
  exact ParallelRuntimeVector.size ..
theorem canonical (B L : ℕ) (key : Bits) (v : NonceBytes) (hv : v.val.length≤B) (g : W → W) :
    host B L g (0,encodeTuple [PRF.funWord key,bytes v.val]) () =
      PMF.pure ((addresses L key v).flatMap (fun a => (g a).take 128),()) := by
  rw [host,SealedTagOnlineSigning.oracle,GaloisRuntimeStream.prepared B L key v hv,PMF.pure_bind,
    ParallelRuntimeVector.host,ParallelInnerRuntime.packets 128 128 (L+1) (by decide) g (addresses L key v)
      (by simp [addresses]) (by simp [addresses,PRF.funWord_length])]
noncomputable def overhead (B L : ℕ) (A : Machine 1) :=
  let P := prepare B L
  let R := (L+1)*128
  let H := ParallelRuntimeVector.port (relay B L A).time 128 128 (L+1)
  InlineFwd.fwdFactor0 (fun _ : Fin 1 => H) H.time R 0*InlineFwd.wsFactor 0*
    KeyedMachineRelay.overhead P A.time P.time R
theorem resource (B L : ℕ) (A : Machine 1) : (machine B L A).cost≤overhead B L A*A.cost := by
  have h : (relay B L A).cost≤KeyedMachineRelay.overhead (prepare B L) A.time (prepare B L).time ((L+1)*128)*A.cost :=
    InlineFwd.cost_fwdMachine_le .. 
  apply (ParallelRuntimeVector.budget _ _ _ _).trans
  exact (Nat.mul_le_mul_left _ h).trans_eq (by unfold overhead;ring)
end Foundations.GaloisAdaptiveStream
