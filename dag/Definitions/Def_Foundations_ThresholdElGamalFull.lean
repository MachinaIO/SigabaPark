import Definitions.Def_Foundations_PrimeShamir
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

/-! Boneh–Shoup §22.3.2 and Exercise 22.8. Threshold hybrid ElGamal
uses an ordinary symmetric encryption algorithm and a fixed key derivation
function. Interpolation recovers the group input to key derivation. -/
namespace Foundations.ThresholdElGamalFull
open Cslib Cslib.Crypto.Protocols.SecretSharing
variable {q N : ℕ} [Fact q.Prime] {G Msg Ct Key : Type} [CommGroup G]

structure Cipher (G Msg Ct Key : Type) where
  derive : G → G → Key
  encrypt : Key → Msg → ProbComp Ct
  decrypt : Key → Ct → Msg

def power (g : G) (a : ZMod q) := g ^ a.val
def ciphertext (c : Cipher G Msg Ct Key) (g pk : G) (m : Msg) (r : ZMod q) :=
  (fun e => (power g r,e)) <$> c.encrypt (c.derive (power g r) (power pk r)) m

def decryptShare (v : G) (a : ZMod q) := power v a

noncomputable def interpolateGroup {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → ZMod q) (y : ZMod q) (w : ι → G) : G :=
  ∏ j, w j ^ ((Lagrange.basis Finset.univ x j).eval y).val

theorem interpolateGroup_eval {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ZMod q)
    (hx : Function.Injective x) (y : ZMod q) (g : G) (hg : g^q=1) (f : Polynomial (ZMod q))
    (hf : f.degree < Fintype.card ι) :
    interpolateGroup x y (fun i => power g (f.eval (x i))) = power g (f.eval y) := by
  have he := congrArg (Polynomial.eval y) (Lagrange.eq_interpolate (s := Finset.univ) hx.injOn
    (by simpa using hf))
  simp only [Lagrange.interpolate_apply,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C] at he
  let a := ∑ j, (f.eval (x j)).val * ((Lagrange.basis Finset.univ x j).eval y).val
  have ha : (a : ZMod q) = f.eval y := by simpa [a] using he.symm
  have hm : g^(a%q)=g^a := by
    conv_rhs => rw [← Nat.mod_add_div a q,pow_add,pow_mul,hg,one_pow,mul_one]
  simp only [interpolateGroup,power,← pow_mul,Finset.prod_pow_eq_pow_sum]
  change g^a = g^(f.eval y).val
  rw [← ha,ZMod.val_natCast,hm]

variable (p : Shamir.Params (ZMod q) (Fin N))

noncomputable def keygen (g : G) := do
  let a ← ProbComp.uniform (ZMod q)
  let r ← ProbComp.uniform (Shamir.Randomness p)
  pure (power g a, Shamir.share p r a)

noncomputable def combine (c : Cipher G Msg Ct Key) (J : Finset (Fin N))
    (ct : G × Ct) (w : J → G) :=
  c.decrypt (c.derive ct.1 (interpolateGroup (fun j : J => p.point j) 0 w)) ct.2

private theorem degree_lt (a : ZMod q) (r : Shamir.Randomness p) (m : ℕ) (h : p.threshold<m) :
    (Shamir.Polynomial.sharingPolynomial a (Shamir.Polynomial.tailPolynomial p.threshold r)).degree < m := by
  apply (Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ ..).trans_le
  exact_mod_cast h

theorem correct (c : Cipher G Msg Ct Key) (g : G) (hg : g^q=1)
    (hC : ∀ k m, ∀ e ∈ (ProbComp.eval (c.encrypt k m)).support, c.decrypt k e=m)
    (J : Finset (Fin N)) (hJ : p.threshold<J.card) (a β : ZMod q) (r : Shamir.Randomness p) (m : Msg)
    (ct : G × Ct) (hct : ct ∈ (ProbComp.eval (ciphertext c g (power g a) m β)).support) :
    combine p c J ct (fun j => decryptShare ct.1 (Shamir.share p r a j)) = m := by
  simp only [ciphertext,ProbComp.eval_map,PMF.mem_support_map_iff] at hct
  obtain ⟨e,he,rfl⟩ := hct
  let f := Shamir.Polynomial.sharingPolynomial a (Shamir.Polynomial.tailPolynomial p.threshold r)
  have hg' : (power g β)^q=1 := by rw [power,pow_right_comm,hg,one_pow]
  have h := interpolateGroup_eval (fun j : J => p.point j) (p.point_injective.comp Subtype.val_injective)
    0 (power g β) hg' f (by simpa using degree_lt p a r _ hJ)
  change c.decrypt (c.derive _ (interpolateGroup _ 0 _)) e=m
  rw [show interpolateGroup (fun j : J => p.point j) 0
       (fun j => decryptShare (power g β) (Shamir.share p r a j)) = power (power g β) (f.eval 0) from h]
  simpa [f,power,pow_right_comm] using hC _ m e he

/-- The missing interpolation node is zero and carries the ordinary public key. -/
def node (L : Finset (Fin N)) : Option L → ZMod q
  | none => 0
  | some j => p.point j

theorem node_injective (L : Finset (Fin N)) : Function.Injective (node p L) := by
  intro i j he
  cases i <;> cases j
  · rfl
  · exact False.elim ((p.point_nonzero _) he.symm)
  · exact False.elim ((p.point_nonzero _) he)
  · exact congrArg some (Subtype.ext (p.point_injective he))

noncomputable def publicShares (L : Finset (Fin N)) (g pk : G) (w : L → ZMod q) (i : Fin N) : G :=
  interpolateGroup (node p L) (p.point i) (fun j => match j with
    | none => pk
    | some j => power g (w j))

theorem publicShares_real (L : Finset (Fin N)) (hL : L.card=p.threshold)
    (g : G) (hg : g^q=1) (a : ZMod q) (r : Shamir.Randomness p) (i : Fin N) :
    publicShares p L g (power g a) (fun j => Shamir.share p r a j) i = power g (Shamir.share p r a i) := by
  let f := Shamir.Polynomial.sharingPolynomial a (Shamir.Polynomial.tailPolynomial p.threshold r)
  have h := interpolateGroup_eval (node p L) (node_injective p L) (p.point i) g hg f
    (degree_lt p a r _ (by simp [hL]))
  refine Eq.trans ?_ h
  unfold publicShares
  congr 1
  funext j
  cases j <;> simp [node,f,Shamir.share]

end Foundations.ThresholdElGamalFull
