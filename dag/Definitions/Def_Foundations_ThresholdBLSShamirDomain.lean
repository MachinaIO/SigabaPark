import Definitions.Def_Foundations_ThresholdBLSSource
import Definitions.Def_Foundations_ThresholdBLSShamir

/-! Runtime Shamir dimensions describe a parameter set exactly when the degree is
less than the roster size and there are enough nonzero public evaluation points. -/
namespace Foundations.ThresholdBLSShamirDomain
open Pairing ThresholdBLSLinear ThresholdBLSSource
open Cslib.Crypto.Protocols.SecretSharing
variable (P : Certified.Params)

def point {n : ℕ} (i : Fin n) : F P := (i.val+1 : ℕ)

theorem value {n : ℕ} (hn : n<P.val.q) (i : Fin n) : (point P i).val=i.val+1 := by
  simpa only [point,ZMod.val_natCast] using Nat.mod_eq_of_lt (show i.val+1<P.val.q by omega)

def params {n d : ℕ} (hd : d<n) (hn : n<P.val.q) : Shamir.Params (F P) (Fin n) where
  threshold := d
  threshold_lt_card := by simpa using hd
  point := point P
  point_injective := by
    intro i j h
    have e := congrArg ZMod.val h
    rw [value P hn,value P hn] at e
    exact Fin.ext (by omega)
  point_nonzero := by
    intro i h
    have e := congrArg ZMod.val h
    rw [value P hn,ZMod.val_zero] at e
    omega

theorem feasible (n d : ℕ) :
    (∃ p : Shamir.Params (F P) (Fin n),p.threshold=d) ↔ d<n ∧ n<P.val.q := by
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨by simpa using p.threshold_lt_card,?_⟩
    let f : Option (Fin n) → F P := Option.elim' 0 p.point
    have hf : Function.Injective f := by
      intro a b h
      cases a <;> cases b
      · rfl
      · exact False.elim (p.point_nonzero _ h.symm)
      · exact False.elim (p.point_nonzero _ h)
      · exact congrArg some (p.point_injective h)
    have h := Fintype.card_le_of_injective f hf
    simpa [F,ZMod.card] using h
  · rintro ⟨hd,hn⟩
    exact ⟨params P hd hn,rfl⟩

theorem empty_source (cap : Limits) (state : List Bool) :
    parse cap (Choice.mk 0 0 [] state).word=some (Choice.mk 0 0 [] state) ∧
    ¬ ∃ p : Shamir.Params (F P) (Fin 0),p.threshold=0 := by
  exact ⟨parse_word _ _ (Nat.zero_le _) (Nat.zero_le _) rfl,by rw [feasible];simp⟩

end Foundations.ThresholdBLSShamirDomain
