import Definitions.Def_Foundations_ThresholdBLSRosterView
import Definitions.Def_Foundations_ThresholdBLSRoster

/-! Replacing the selected victim by an independent challenge and forgetting cap-only slots preserves the uniform law on the selected roster. -/
namespace Foundations.ThresholdBLSRosterMarginal
open SigabaNeo Cslib Pairing ThresholdBLSLinear Probability.PMF
variable {S : Type} [Fintype S] [Nonempty S]

def join (n m : ℕ) : ((Fin n → S) × (Fin m → S)) ≃ (Fin (n+m) → S) where
  toFun p := Fin.append p.1 p.2
  invFun f := (fun i => f (Fin.castAdd m i),fun i => f (Fin.natAdd n i))
  left_inv p := by ext i <;> simp
  right_inv f := by funext i;induction i using Fin.addCases <;> simp

theorem restrict {n N : ℕ} (hn : n≤N) {Y : Type} (test : (Fin n → S) → PMF Y) :
    (uniformOfFintype (Fin N → S)).bind (fun r => test (fun i => r (Fin.castLE hn i)))=
      (uniformOfFintype (Fin n → S)).bind test := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [←uniformOfFintype_map_equiv (join (S:=S) n m),PMF.bind_map,←uniformOfFintype_prod,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext r
  simp only [PMF.bind_map,Function.comp_def,join,Equiv.coe_fn_mk]
  change ((uniformOfFintype (Fin m → S)).bind fun t => test (fun i => Fin.append r t (Fin.castAdd m i)))=_
  simp

def changeKey {n : ℕ} (v : Fin n) (k : S) (r : Fin n → S) (i : Fin n) := if i=v then k else r i

def exchange {n : ℕ} (v : Fin n) : (S × (Fin n → S)) ≃ (S × (Fin n → S)) where
  toFun p := (p.2 v,changeKey v p.1 p.2)
  invFun p := (p.2 v,changeKey v p.1 p.2)
  left_inv p := by
    apply Prod.ext
    · simp [changeKey]
    · funext i;by_cases h : i=v <;> simp [changeKey,h]
  right_inv p := by
    apply Prod.ext
    · simp [changeKey]
    · funext i;by_cases h : i=v <;> simp [changeKey,h]

theorem replace_draw {n : ℕ} (v : Fin n) {Y : Type} (test : (Fin n → S) → PMF Y) :
    (uniformOfFintype S).bind (fun k => (uniformOfFintype (Fin n → S)).bind (fun r => test (changeKey v k r)))=
      (uniformOfFintype (Fin n → S)).bind test := by
  have eq := congrArg (fun μ : PMF (S × (Fin n → S)) => μ.bind (fun p => test p.2)) (uniformOfFintype_map_equiv (exchange (S:=S) v))
  rw [PMF.bind_map,←uniformOfFintype_prod,PMF.bind_bind] at eq
  simpa only [PMF.bind_bind,PMF.bind_map,Function.comp_def,exchange,Equiv.coe_fn_mk,PMF.bind_const] using eq

variable (P : Certified.Params) (c : ThresholdBLSSource.Choice) (v : Fin c.n) {N : ℕ} (hn : c.n≤N)
theorem roster {Y : Type} (test : (Fin c.n → F P) → PMF Y) :
    (BLSGroupROM.uniformScalar P).bind (fun k => (uniformOfFintype (Fin N → F P)).bind
      (fun r => test (ThresholdBLSRosterView.keys P c v hn (ThresholdBLSSecurity.field P k) r)))=
    (uniformOfFintype (Fin c.n → F P)).bind test := by
  rw [←replace_draw v test,←uniformOfFintype_map_equiv (ThresholdBLSRoster.equiv P),PMF.bind_map]
  apply congrArg (PMF.bind _);funext k
  exact restrict hn (fun r => test (changeKey v (ThresholdBLSSecurity.field P k) r))

end Foundations.ThresholdBLSRosterMarginal
