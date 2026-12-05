import Definitions.Def_Foundations_SAEPTwoBlocks

/-! # Blinding, predicting two low blocks, and removing the first RSA blinder
Both predictor calls receive public ciphertexts. Their random coins are
sampled independently conditional on the multipliers. -/
namespace Foundations.SAEPBlindPredictor
open SAEPTwoBlocks SAEPRecoverRSA SAEPAffineRecovery
variable {N : ℕ} [NeZero N]

def first (y : ZMod N) (e : ℕ) (b : (ZMod N)ˣ) := (b : ZMod N)^e*y
def second (y : ZMod N) (e : ℕ) (b : (ZMod N)ˣ) (a : ZMod N) := a^e*first y e b

def finish (k : ℕ) (b : (ZMod N)ˣ) (a : ZMod N) (r s : ℕ) : Option (ZMod N) :=
  (decode N (bound N k) k a r s).map (fun u => (↑b⁻¹ : ZMod N)*(u : ZMod N))

noncomputable def predict (P : ZMod N → PMF ℕ) (y : ZMod N) (e k : ℕ)
    (b : (ZMod N)ˣ) (a : ZMod N) :=
  (P (first y e b)).bind fun r => (P (second y e b a)).map fun s => finish k b a r s

theorem images (x : ZMod N) (e : ℕ) (b : (ZMod N)ˣ) (a : ZMod N) :
    first (x^e) e b=((b : ZMod N)*x)^e ∧ second (x^e) e b a=(a*((b : ZMod N)*x))^e := by
  simp [first,second,mul_pow]

theorem correct {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (k : ℕ) (bp : bound (p*q) k≤p) (bq : bound (p*q) k≤q)
    (unit : IsUnit ((2:ZMod (p*q))^k)) (x : ZMod (p*q)) (b : (ZMod (p*q))ˣ)
    (a : ZMod (p*q)) (good : a∉exceptional (p*q) (bound (p*q) k)) :
    finish k b a ((b*x).val%2^k) ((a*(b*x)).val%2^k)=some x := by
  have dec := SAEPTwoBlocks.recover hp hq k bp bq unit a good (b*x).val (a*(b*x)).val
    (ZMod.val_lt _) (ZMod.val_lt _) (by simp)
  rw [finish,dec];simp [←mul_assoc]

theorem success {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (e k : ℕ) (bp : bound (p*q) k≤p) (bq : bound (p*q) k≤q)
    (unit : IsUnit ((2:ZMod (p*q))^k)) (x : ZMod (p*q)) (b : (ZMod (p*q))ˣ)
    (a : ZMod (p*q)) (good : a∉exceptional (p*q) (bound (p*q) k))
    (P : ZMod (p*q) → PMF ℕ) :
    P ((b*x)^e) ((b*x).val%2^k) * P ((a*(b*x))^e) ((a*(b*x)).val%2^k) ≤
      predict P (x^e) e k b a (some x) := by
  classical
  rw [predict,PMF.bind_apply,(images x e b a).1,(images x e b a).2]
  apply le_trans _ (ENNReal.le_tsum ((b*x).val%2^k))
  gcongr
  rw [PMF.map_apply]
  apply le_trans _ (ENNReal.le_tsum ((a*(b*x)).val%2^k))
  simp [correct hp hq k bp bq unit x b a good]
end Foundations.SAEPBlindPredictor
