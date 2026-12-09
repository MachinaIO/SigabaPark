import Definitions.Def_Foundations_ThresholdSpanTape
import Definitions.Def_Foundations_ThresholdAccessSharing

/-! Construction 22.1 with an explicit list of authorized sets. One output
word represents one occurrence of a party in one authorized set. Public
enumerations fix the order of coin and output coordinates. -/
namespace Foundations.ThresholdAccessFamilyTape
open Cslib SigabaNeo.Lattices.Algo PrimeShamirWords PrimeShamirTapeSchemes
open ThresholdAccessSharing ThresholdSpanTape Cslib.Probability.PMF
open scoped ENNReal
variable {q N k m : ℕ} [Fact q.Prime] {A : Family N}
abbrev Slot {N : ℕ} (A : Family N) := (i : Fin N) × Slots A i

def coins (e : Fin k ≃ A × Fin N) (r : Fin k → ZMod q) : Coins q A := fun S j => r (e.symm (S,j))

noncomputable def scalar (hs : ∀ S : A, S.val.Nonempty) (e : Fin k ≃ A × Fin N) (t : Slot A) : Linear q k where
  toFun v := share hs v.1 (coins e v.2) t.1 t.2
  map_add' u v := by
    simp only [share,ThresholdAccessSharing.row,coins,Prod.fst_add,Prod.snd_add,Pi.add_apply,Finset.sum_add_distrib]
    split <;> abel
  map_smul' s v := by
    simp only [share,ThresholdAccessSharing.row,coins,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> simp [mul_sub,mul_add,Finset.mul_sum]

def coinEquiv (e : Fin k ≃ A × Fin N) : (Fin k → ZMod q) ≃ Coins q A where
  toFun := coins e
  invFun r := fun i => r (e i).1 (e i).2
  left_inv r := by funext i; simp [coins]
  right_inv r := by funext S j; simp [coins]

noncomputable def forms (hs : ∀ S : A, S.val.Nonempty) (e : Fin k ≃ A × Fin N) (v : Fin m ≃ Slot A) :=
  fun j => coefficients (scalar (q := q) hs e (v j))

theorem dealer_law {w : ℕ} (hw : 2*q≤2^w) (b : ℕ) (hs : ∀ S : A, S.val.Nonempty)
    (e : Fin k ≃ A × Fin N) (v : Fin m ≃ Slot A) (a : ZMod q) :
    (sharing w b (forms (q := q) hs e v)).run (toBits w a.val) =
      (LinearSigma.draws q b k).map (fun r => pack w (fun j => share hs a (coins e r) (v j).1 (v j).2)) := by
  simpa only [forms,coefficients_eval,scalar,LinearMap.coe_mk,AddHom.coe_mk] using sharing_law hw b (forms (q := q) hs e v) a

noncomputable def visible (v : Fin m ≃ Slot A) (L : Finset (Fin N)) := Finset.univ.filter (fun i => (v i).1∈L)

theorem private_view {w : ℕ} (hw : 2*q≤2^w) (b : ℕ) (hs : ∀ S : A, S.val.Nonempty)
    (e : Fin k ≃ A × Fin N) (v : Fin m ≃ Slot A) (L : Finset (Fin N)) (hu : ∀ S : A, ¬ S.val⊆L) (a z : ZMod q) :
    SigmaProtocol.StatClose (PrimeShamirTapePrivacy.view w b (forms (q := q) hs e v) (visible v L) a)
      (PrimeShamirTapePrivacy.view w b (forms (q := q) hs e v) (visible v L) z) ((k:ℝ≥0∞)*((q:ℝ≥0∞)/2^b)) := by
  let F (f : (i : L) → Slots A i → ZMod q) (j : visible v L) :=
    f ⟨(v j.val).1,(Finset.mem_filter.mp j.property).2⟩ (v j.val).2
  have h := congrArg (PMF.map F) (ThresholdAccessSharing.privacy hs L hu a z)
  unfold ThresholdAccessSharing.view at h
  rw [← uniformOfFintype_map_equiv (coinEquiv (q := q) e)] at h
  simp only [PMF.map_comp] at h
  apply PrimeShamirTapePrivacy.private_of_ideal hw
  simpa only [forms,coefficients_eval,scalar,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_def,F,coinEquiv,
    Equiv.coe_fn_mk] using h

theorem recover_set {w : ℕ} (hw : 2*q≤2^w) (hs : ∀ S : A, S.val.Nonempty) (S : A) {l : ℕ} (e : Fin l ≃ S.val)
    (a : ZMod q) (r : Coins q A) : (recovery w (fun _ : Fin l => (1:ZMod q))).run
      (pack w (fun j => share hs a r (e j) ⟨S,(e j).property⟩))=PMF.pure (toBits w a.val) := by
  have h := e.sum_comp (fun i : S.val => share hs a r i ⟨S,i.property⟩)
  rw [recover hw]
  simp only [one_mul]
  rw [h,correct hs a r S]

end Foundations.ThresholdAccessFamilyTape
