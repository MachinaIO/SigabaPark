import Definitions.Def_Foundations_GaloisCounterSchedule
import Definitions.Def_Foundations_ParallelInnerRuntime
import Definitions.Def_Foundations_PRFOutputBlocksTape

/-! Run the primitive on the mask and every payload counter from a runtime GCM IV. -/
namespace Foundations.GaloisRuntimeStream
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open GaloisBlockQueries GaloisVariableCounter GaloisHashedIV GaloisSerializedDigest GaloisConcreteField
abbrev W := List Bool
def unpack (j : ℕ) : Prog 42 := PRFOutputBlocks.Tape.flattenP 128 j ⨾ .prim (.copy 41 2)
noncomputable def unpackM (j : ℕ) := boundedM (unpack j) (j*257)
theorem shape (j : ℕ) : (unpack j).LoopFree ∧ (unpack j).CoinFree :=
  ⟨⟨(PRFOutputBlocks.Tape.flat_flags ..).1,trivial⟩,
    Bool.and_eq_true_iff.mpr ⟨(PRFOutputBlocks.Tape.flat_flags ..).2,rfl⟩⟩
theorem unpacked (xs : List W) (width : ∀ x∈xs,x.length≤128) :
    (unpackM xs.length).run (encodeTuple xs)=PMF.pure xs.flatten := by
  have lim := Glue.length_encodeTuple_le xs 128 width
  rw [unpackM,run_boundedM _ (shape ..).1 (shape ..).2,List.take_of_length_le (Nat.le_succ_of_le lim),
    unpack,run_seq,run_prim]
  have h := (PRFOutputBlocks.Tape.flat_law 128 xs (inputStore 0 (encodeTuple xs)) rfl (by rfl) (by rfl) width).1
  simpa [Prim.apply,inputStore] using congrArg PMF.pure h

noncomputable def prepare (B L : ℕ) := (GaloisCounterSchedule.machine B L).andThenLin (unpackM (L+1))
noncomputable def driver (B L : ℕ) := OutQ.outQuery (ThresholdOracleClock.machine (prepare B L)) ((L+1)*128)
noncomputable def machine (B L : ℕ) := ParallelRuntimeVector.machine 128 128 (L+1) (driver B L)
noncomputable def addresses (L : ℕ) (key : Bits) (v : NonceBytes) :=
  (List.range (L+1)).map fun j => PRF.funWord (offset (initial (bits.symm key) v) j)
theorem prepared (B L : ℕ) (key : Bits) (v : NonceBytes) (hv : v.val.length≤B) :
    (prepare B L).run (encodeTuple [PRF.funWord key,bytes v.val])=PMF.pure (addresses L key v).flatten := by
  rw [prepare,Machine.run_andThenLin,GaloisCounterSchedule.law B L key v hv,PMF.pure_bind]
  have len : (addresses L key v).length=L+1 := by simp [addresses]
  change (unpackM (L+1)).run (encodeTuple (addresses L key v))=_
  simpa only [len] using unpacked (addresses L key v) (by simp [addresses,PRF.funWord_length])

theorem stream (B L : ℕ) (key : Bits) (v : NonceBytes) (hv : v.val.length≤B) (g : W → W) :
    (machine B L).runWith (ParallelRuntimeVector.host g) (encodeTuple [PRF.funWord key,bytes v.val]) () =
      PMF.pure ((addresses L key v).flatMap (fun a => (g a).take 128),()) := by
  let O := ParallelRuntimeVector.host (ParallelRuntimeVector.bytes 128 128 g (L+1))
  have limit (w : W) (s : Unit) (z : W × Unit) (hz : z∈(O (0,w) s).support) : z.1.length≤(L+1)*128 := by
    change z∈(PMF.pure _).support at hz
    rw [PMF.mem_support_pure_iff] at hz
    subst z
    exact ParallelRuntimeVector.size ..
  rw [machine,ParallelRuntimeVector.law,driver,OutQ.runWith_outQuery _ _ O _ _ (ThresholdOracleClock.halts _ _ _ _) limit,
    ThresholdOracleClock.law,LamportR.runWith_closed,prepared B L key v hv,PMF.pure_map,PMF.pure_bind]
  change PMF.pure (_,())=_
  rw [ParallelInnerRuntime.packets 128 128 (L+1) (by decide) g (addresses L key v)
    (by simp [addresses]) (by simp [addresses,PRF.funWord_length])]
end Foundations.GaloisRuntimeStream
