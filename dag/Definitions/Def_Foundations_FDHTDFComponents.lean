import Definitions.Def_Foundations_ROMHashImpl
import Definitions.Def_Foundations_TDFExchange_Security
import Definitions.Def_Foundations_ElGamal_Machines

/-! # TDP and ROM-machine components of full-domain hash

Boneh–Shoup Theorem 13.3, pp. 534–535. The TDF implementation's sampled images
must cover the full ROM range. Signing invokes the compiled ROM KDF and trapdoor
inversion. Verification invokes the public forward machine and reuses the same
ROM state. The component cost charges those machines only. -/
namespace Foundations.FDHTDFComponents
open SigabaNeo Cslib ROM
variable (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig) (h : ROM.Params)

noncomputable def digest (m : Word) := (ROMHashImpl.kdf h).out1 h 0 (ROMKDF.paramsWord h) [m]

noncomputable def sign (sk m : Word) (s : State) : PMF (Word × State) := do
  let (y,r) ← digest h m s
  let x ← TDF.invert p i sk y
  return (x,r)

noncomputable def verify (pk m x : Word) (s : State) : PMF (Bool × State) := do
  let y ← TDF.eval p i pk x
  let (z,r) ← digest h m s
  return (y == z,r)

theorem digest_eq (m : Word) (s : State) (valid : m.length ≤ h.maxInput)
    (good : ROMHashImpl.Sized h s) : digest h m s = ROM.hash h false m s := by
  simpa [digest,ROMHashImpl.kdf] using ROMHashImpl.eval_law ROMKDF.sig 0 (ROMKDF.paramsWord h)
    [m] h (ROMHashImpl.kdfCap h) rfl
    (by simp [ROMHashImpl.kdfCap,encodeTuple,Turing.MultiTapeTM.length_frame]; omega)
    (by simpa using valid) s good

theorem stored (m : Word) (s : State) (valid : m.length ≤ h.maxInput) (r : Word × State)
    (hr : r ∈ (ROM.hash h false m s).support) : r.2.table.lookup m = some r.1 := by
  cases hit : s.table.lookup m with
  | some y =>
    rw [hash_hit _ _ _ _ _ valid hit,PMF.mem_support_pure_iff] at hr
    subst r
    exact hit
  | none =>
    rw [hash_fresh _ _ _ _ valid hit] at hr
    obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    simp [program]

theorem eval_point (pk x y : Word) (hy : y ∈ (TDF.eval p i pk x).support) :
    TDF.eval p i pk x = PMF.pure y := by
  obtain ⟨w,hw⟩ := ElGamalM.run_pure_of_det (i.machine TDF.Alg.eval)
    (i.deterministic _ rfl) (encodeTuple [TDF.paramsWord p,pk,x])
  have law : TDF.eval p i pk x =
      PMF.pure ((decodeTuple (TDF.sig TDF.Alg.eval).outputs.length w).getD 0 []) := by
    unfold TDF.eval out1 SigabaNeo.Impl.run
    rw [hw]
    simp
  rw [law,PMF.mem_support_pure_iff] at hy
  rw [law,hy]

end Foundations.FDHTDFComponents
