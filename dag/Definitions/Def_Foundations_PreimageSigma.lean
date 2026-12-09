import Definitions.Def_Foundations_Game
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic

/-! # Preimage and Guillou–Quisquater Sigma conversations

Boneh–Shoup v0.6, Figures 19.9–19.10 and Theorems 19.12–19.13, pp. 780–782.
Both groups use multiplicative notation. The transcript laws use exact uniform finite-group
randomness. The RSA extractor uses public exponents and Bézout coefficients only.
-/
namespace Foundations.PreimageSigma
open Cslib

variable {G H : Type} [CommGroup G] [CommGroup H]

def response (r x : G) (c : ℕ) := r*x^c
def Accept (f : G →* H) (y t : H) (c : ℕ) (z : G) := f z = t*y^c

theorem correct (f : G →* H) (r x : G) (c : ℕ) :
    Accept f (f x) (f r) c (response r x c) := by simp [Accept,response]

def simPair (f : G →* H) (y : H) (c : ℕ) (z : G) := (f z / y^c,z)
theorem sim_accept (f : G →* H) (y : H) (c : ℕ) (z : G) :
    Accept f y (simPair f y c z).1 c z := by simp [Accept,simPair]

theorem simulate [Fintype G] (f : G →* H) (x : G) (c : ℕ) :
    (Probability.PMF.uniformOfFintype G).map (simPair f (f x) c) =
      (Probability.PMF.uniformOfFintype G).map (fun r => (f r,response r x c)) := by
  have h := congrArg (PMF.map (simPair f (f x) c))
    (Probability.PMF.uniformOfFintype_map_equiv (Equiv.mulRight (x^c)))
  simpa only [PMF.map_comp,Function.comp_def,Equiv.coe_mulRight,simPair,map_mul,map_pow,
    mul_div_cancel_right,response] using h.symm

theorem ratio (f : G →* H) {y t : H} {c d : ℕ} {z w : G}
    (h : Accept f y t c z) (h' : Accept f y t d w) (hd : d≤c) :
    f (z/w) = y^(c-d) := by
  have hpow : y^c = y^(c-d)*y^d := by rw [← pow_add, Nat.sub_add_cancel hd]
  rw [map_div,h,h',hpow]
  apply (div_eq_iff_eq_mul).2
  ac_rfl

def extract (z w : G) (c d m : ℕ) :=
  if d≤c then (z/w)^m.gcdB (c-d) else (w/z)^m.gcdB (d-c)

private theorem ordered (f : G →* H) {y t : H} {z w : G} {c d N : ℕ}
    (h : Accept f y t c z) (h' : Accept f y t d w) (hd : d<c) (hc : c<N)
    (bound : N ≤ (Nat.card G*Nat.card H).minFac) :
    f ((z/w)^(Nat.card H).gcdB (c-d))=y := by
  have hg := Nat.coprime_of_lt_minFac (n:=Nat.card G*Nat.card H) (m:=c-d) (by omega) (by omega)
  have co : (Nat.card H).Coprime (c-d) := Nat.coprime_mul_iff_left.mp hg |>.2
  rw [map_zpow,ratio _ h h' hd.le]
  exact (powCoprime (G:=H) co).left_inv y

theorem extract_spec (f : G →* H) {y t : H} {z w : G} {N : ℕ} (c d : Fin N) (hne : c≠d)
    (bound : N ≤ (Nat.card G*Nat.card H).minFac)
    (h : Accept f y t c z) (h' : Accept f y t d w) :
    f (extract z w c d (Nat.card H)) = y := by
  have ne := fun e => hne (Fin.ext e)
  unfold extract
  split
  · exact ordered f h h' (by omega) c.isLt bound
  · exact ordered f h' h (by omega) d.isLt bound

def power (G : Type) [CommGroup G] (e : ℕ) : G →* G := powMonoidHom e

def rsaExtract (y z w : G) (e c d : ℕ) :=
  if d≤c then y ^ e.gcdA (c-d) * (z/w)^e.gcdB (c-d)
  else y ^ e.gcdA (d-c) * (w/z)^e.gcdB (d-c)

private theorem rsa_ordered {y t z w : G} {e c d : ℕ} (hp : e.Prime) (hc : c<e) (hd : d<c)
    (h : Accept (power G e) y t c z) (h' : Accept (power G e) y t d w) :
    (y^e.gcdA (c-d)*(z/w)^e.gcdB (c-d))^e = y := by
  have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega : 0<c-d) (by omega : c-d<e))
  have bez := e.gcd_eq_gcd_ab (c-d)
  rw [cop.gcd_eq_one] at bez
  have rat : (z/w)^e = y^(c-d) := ratio _ h h' hd.le
  have comm (u : G) (a : ℤ) : (u^a)^e = (u^e)^a := by
    simp only [← zpow_natCast, ← zpow_mul, mul_comm a] 
  rw [mul_pow,comm y,comm (z/w),rat,← zpow_natCast,← zpow_natCast y (c-d),
    ← zpow_mul,← zpow_mul,← zpow_add,← bez]
  simp

theorem rsa_extract_spec {y t z w : G} {e : ℕ} (hp : e.Prime) (c d : Fin e) (hne : c≠d)
    (h : Accept (power G e) y t c z) (h' : Accept (power G e) y t d w) :
    (rsaExtract y z w e c d)^e = y := by
  have ne := fun eq => hne (Fin.ext eq)
  unfold rsaExtract
  split
  · exact rsa_ordered hp c.isLt (by omega) h h'
  · exact rsa_ordered hp d.isLt (by omega) h' h
end Foundations.PreimageSigma
