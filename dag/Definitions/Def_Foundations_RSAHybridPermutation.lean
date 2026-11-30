import Definitions.Def_Foundations_RSATDF_MachineLemmas
import Definitions.Def_Foundations_OAEPGuard
/-! # The image test for canonical RSA residues
The power map is a permutation on all residues, including non-units.
Consequently the TDF image oracle in Theorem 12.3 is constant yes on
canonical residues and the OAEP image guard is redundant there. -/
namespace Foundations.RSAHybridPermutation
variable {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime) (different : p≠q)
variable (ed : e*d%((p-1)*(q-1))=1)
include hp hq in
private theorem pos : 0<p*q := Nat.mul_pos hp.pos hq.pos
def power (ex : ℕ) (x : Fin (p*q)) : Fin (p*q) := ⟨x.val^ex%(p*q),Nat.mod_lt _ (pos hp hq)⟩
def permutation : Fin (p*q) ≃ Fin (p*q) where
  toFun := power hp hq e
  invFun := power hp hq d
  left_inv x := Fin.ext (RSATDF.MachineLemmas.rsa_inv hp hq different ed x.isLt)
  right_inv x := Fin.ext (RSATDF.MachineLemmas.rsa_inv hp hq different (by simpa [Nat.mul_comm d e] using ed) x.isLt)

include different ed in
theorem image_test (c : Fin (p*q)) : decide (power hp hq e (power hp hq d c)=c)=true :=
  decide_eq_true ((permutation hp hq different ed).apply_symm_apply c)
include different ed in
theorem canonical_guard {M : Type} (U : Fin (p*q) → ROM.Game (Option M)) :
    OAEPGuard.decrypt (power hp hq e) (power hp hq d) U = fun c => U (power hp hq d c) :=
  OAEPGuard.permutation (permutation hp hq different ed) U
end Foundations.RSAHybridPermutation
