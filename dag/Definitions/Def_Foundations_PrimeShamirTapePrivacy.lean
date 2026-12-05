import Definitions.Def_Foundations_PrimeShamirTapeSchemes

/-! Joint coalition privacy of the bounded-coin dealer. Its output is decoded
from the machine tape before taking the shares held by the coalition. -/
namespace Foundations.PrimeShamirTapePrivacy
open SigabaNeo Cslib SigabaNeo.Lattices.Algo PrimeShamirWords PrimeShamirTapeSchemes
open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability.PMF
open scoped ENNReal
variable {q N k : ℕ} [Fact q.Prime]

def observe (w : ℕ) (J : Finset (Fin N)) (u : List Bool) (i : J) :=
  LinearSigma.unpack q w N u i.val

noncomputable def view (w b : ℕ) (cs : Fin N → Form q k) (J : Finset (Fin N)) (a : ZMod q) :=
  ((sharing w b cs).run (toBits w a.val)).map (observe (q := q) w J)

theorem view_law {w : ℕ} (hw : 2*q≤2^w) (b : ℕ) (cs : Fin N → Form q k) (J : Finset (Fin N)) (a : ZMod q) :
    view w b cs J a=(LinearSigma.draws q b k).map (fun r i => eval (cs i.val) a r) := by
  rw [view,sharing_law hw,PMF.map_comp]
  congr 1; funext r i
  exact congrFun (unpack_pack (by omega) _) i.val

theorem private_of_ideal {w : ℕ} (hw : 2*q≤2^w) (b : ℕ) (cs : Fin N → Form q k) (J : Finset (Fin N))
    (a z : ZMod q) (h : (uniformOfFintype (Fin k → ZMod q)).map (fun r i => eval (cs (i:J).val) a r) =
      (uniformOfFintype (Fin k → ZMod q)).map (fun r i => eval (cs (i:J).val) z r)) :
    SigmaProtocol.StatClose (view w b cs J a) (view w b cs J z) ((k:ℝ≥0∞)*((q:ℝ≥0∞)/2^b)) := by
  let U := uniformOfFintype (Fin k → ZMod q)
  have hs : (fun i : J => eval (cs i.val) a 0) ∈ (U.map (fun r i => eval (cs (i:J).val) a r)).support :=
    (PMF.mem_support_map_iff ..).2 ⟨0,by simp [U],rfl⟩
  rw [show U=uniformOfFintype (Fin k → ZMod q) by rfl,h] at hs
  obtain ⟨v,_,hv⟩ := (PMF.mem_support_map_iff ..).1 hs
  have he (r : Fin k → ZMod q) (i : J) : eval (cs i.val) z (r+v)=eval (cs i.val) a r := by
    have hh := congrFun hv i
    simp only [eval,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] at hh
    simp only [eval,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    linear_combination hh
  have e := LinearSigma.draws_shift b k v (fun r i => eval (cs (i:J).val) z r)
  simp only [he] at e
  rw [view_law hw,view_law hw]
  exact fun E => ⟨(e E).2,(e E).1⟩

theorem shamir_private {w : ℕ} (hw : 2*q≤2^w) (b : ℕ) (p : Shamir.Params (ZMod q) (Fin N))
    (J : Finset (Fin N)) (hj : ¬Shamir.authorized p J) (a z : ZMod q) :
    SigmaProtocol.StatClose (view w b (shamirRow p) J a) (view w b (shamirRow p) J z)
      ((p.threshold:ℝ≥0∞)*((q:ℝ≥0∞)/2^b)) := by
  apply private_of_ideal hw
  simpa only [shamir_eval,viewDistOf,Shamir.scheme,Shamir.schemeWith,Shamir.uniformTailSampler] using (Shamir.scheme p).view_indist J hj a z

theorem additive_private {w : ℕ} (hw : 2*q≤2^w) (b : ℕ) (J : Finset (Fin (k+1))) (hj : J≠Finset.univ)
    (a z : ZMod q) : SigmaProtocol.StatClose (view w b additiveRow J a) (view w b additiveRow J z)
      ((k:ℝ≥0∞)*((q:ℝ≥0∞)/2^b)) := by
  apply private_of_ideal hw
  simpa only [additive_eval,viewDistOf,PrimeShamirSpecial.additive] using (PrimeShamirSpecial.additive (q := q) k).view_indist J hj a z

end Foundations.PrimeShamirTapePrivacy
