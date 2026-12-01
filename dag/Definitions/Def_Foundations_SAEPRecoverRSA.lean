import Definitions.Def_Foundations_SAEPShortSolver
import Definitions.Def_Foundations_SAEPAffineRecovery

/-! # Reconstructing a short RSA representative from its two low blocks
The public affine coefficient and offset are all that the Euclidean decoder
uses. The factors occur only in the sufficient condition for uniqueness. -/
namespace Foundations.SAEPRecoverRSA
open SAEPShortSolver SAEPAffineRecovery
variable (N : ℕ) [NeZero N]

theorem high_block (B : ℕ) (small : B ≤ N) (a b : ZMod N)
    (good : a ∉ exceptional N B)
    (unit : ∀ j ∈ differences B, j ≠ 0 → IsUnit (j : ZMod N))
    (u v : Fin B) (eq : (v.val : ZMod N) = a * (u.val : ZMod N) + b) :
    recover N a.val b.val B = some (u.val : ℤ) := by
  have hn := NeZero.pos N
  have cert := recover_spec N a.val b.val B hn
  let f (x : ℤ) := (a.val : ℤ)*x+b.val
  have castEq : ((v.val : ℤ) : ZMod N) = (f u.val : ZMod N) := by
    simpa [f] using eq
  have residues := (ZMod.intCast_eq_intCast_iff' ..).mp castEq
  have hv : (v.val : ℤ) < N := by exact_mod_cast lt_of_lt_of_le v.isLt small
  rw [Int.emod_eq_of_lt (by positivity) hv] at residues
  cases h : recover N a.val b.val B with
  | none =>
    rw [h] at cert
    exact False.elim (cert u.val ⟨by positivity,by have := u.isLt;omega,by
      change f u.val % N < _
      rw [←residues];exact_mod_cast v.isLt⟩)
  | some x =>
    rw [h] at cert
    obtain ⟨hx,hk,hw⟩ := cert
    change f x % N < _ at hw
    have hy := Int.emod_nonneg (f x) (by exact_mod_cast hn.ne' : (N:ℤ)≠0)
    let u' : Fin B := ⟨x.toNat,by omega⟩
    let v' : Fin B := ⟨(f x % N).toNat,by omega⟩
    have two : (v'.val : ZMod N) = a*(u'.val : ZMod N)+b := by
      change (((f x % N).toNat : ℕ) : ZMod N) = a*(x.toNat : ZMod N)+b
      rw [←Int.cast_natCast,←Int.cast_natCast x.toNat,Int.toNat_of_nonneg hy,
        Int.toNat_of_nonneg hx,ZMod.intCast_mod]
      simp [f]
    have same := congrArg Fin.val (unique N B a b good unit u v u' v' eq two)
    change u.val=x.toNat at same
    congr 1
    omega

/-- The decoder takes public modulus and multiplier, the number of high
blocks, the low width, and the two observed low blocks. -/
def decode (B k : ℕ) (a : ZMod N) (r s : ℕ) : Option ℤ :=
  let b := (a*r-s)*((2 : ZMod N)^k)⁻¹
  (recover N a.val b.val B).map (fun x => (r:ℤ)+2^k*x)

theorem rsa_recovery {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (B k : ℕ) (bp : B≤p) (bq : B≤q) (a : ZMod (p*q))
    (good : a∉exceptional (p*q) B) (powUnit : IsUnit ((2 : ZMod (p*q))^k))
    (r s : ℕ) (u v : Fin B)
    (relation : (s:ZMod (p*q))+2^k*v.val=a*((r:ZMod (p*q))+2^k*u.val)) :
    decode (p*q) B k a r s = some ((r:ℤ)+2^k*u.val) := by
  have small := bp.trans (Nat.le_mul_of_pos_right p hq.pos)
  have eq := affine (p*q) k a r s u.val v.val powUnit relation
  dsimp only [decode]
  rw [high_block (p*q) B small _ _ good (rsa_unit hp hq bp bq) u v eq]
  rfl

end Foundations.SAEPRecoverRSA
