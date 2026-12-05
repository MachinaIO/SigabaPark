import Definitions.Def_Foundations_ThresholdDKGPublicSim
import Mathlib.Algebra.Polynomial.OfFn

/-! Extraction in Theorem 22.12, after the soundness hybrid. Any k distinct
honest recipients' local decryption keys suffice to interpolate a selected,
valid dealer's coefficient vector. Only the correctness proof uses discrete
logarithms of the public commitments. -/
namespace Foundations.ThresholdDKGExtract
open Polynomial ThresholdDealerSharing ThresholdFeldmanSharing ThresholdElGamalFull
variable {q k N : ℕ} [Fact q.Prime] {G PK SK Coins Ct : Type} [CommGroup G]

noncomputable def extract (x : Fin N → ZMod q) (idx : Fin k → Fin N)
    (sk : Fin k → SK) (dec : SK → Ct → ZMod q) (t : Proposal N k G Ct) :=
  Polynomial.toFn k (Lagrange.interpolate Finset.univ (x ∘ idx) (fun j => dec (sk j) (t.ciphertext (idx j))))

theorem eval_coeff (c : Fin k → ZMod q) (x : ZMod q) : (ofFn k c).eval x=share c x := by
  rw [ofFn_eq_sum_monomial,eval_finsetSum]
  simp [share,eval_monomial]

theorem reconstruct (g : G) (hg : g^q=1) (hinj : Function.Injective (power (q:=q) g))
    (pk : Fin N → PK) (x : Fin N → ZMod q) (idx : Fin k → Fin N) (hx : Function.Injective (x ∘ idx))
    (sk : Fin k → SK) (enc : PK → ZMod q → Coins → Ct) (dec : SK → Ct → ZMod q)
    (hc : ∀ j a r, dec (sk j) (enc (pk (idx j)) a r)=a) (t : Proposal N k G Ct)
    (ht : relation g pk x enc t) (inGroup : ∀ j, ∃ a : ZMod q,t.commitment j=power g a) :
    t.commitment=commit g (extract x idx sk dec t) ∧
    ∀ j,dec (sk j) (t.ciphertext (idx j))=share (extract x idx sk dec t) (x (idx j)) := by
  choose c cc using inGroup
  have hcom : t.commitment=commit g c := funext cc
  have hval (j : Fin k) : dec (sk j) (t.ciphertext (idx j))=share c (x (idx j)) := by
    have h := accepted_decrypt g pk x enc dec (sk j) (idx j) (hc j) t ht
    rw [hcom] at h
    exact (accepts_iff g hg hinj _ _ _).mp h
  have he := Lagrange.eq_interpolate_of_eval_eq (s:=Finset.univ) hx.injOn
    (f:=ofFn k c) (by simpa using ofFn_degree_lt c)
    (r:=fun j => dec (sk j) (t.ciphertext (idx j))) (fun j _ => (eval_coeff c _).trans (hval j).symm)
  have eq : extract x idx sk dec t=c := by rw [extract,← he,toFn_comp_ofFn_eq_id]
  exact eq ▸ ⟨hcom,hval⟩

end Foundations.ThresholdDKGExtract
