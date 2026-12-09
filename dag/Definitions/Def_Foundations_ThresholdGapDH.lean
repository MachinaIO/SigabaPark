import Definitions.Def_Foundations_ThresholdGapSpan
import Definitions.Def_Foundations_ThresholdFeldmanSharing

/-! Games 22.9–10. The linear one-more DH oracle evaluates a matrix of
bilinear coefficients in the exponent. A message occupies one column.
Evaluation rows answer partial exponentiation queries. A correct full
exponentiation for an underserved message yields both components of a
winning one-more DH output: the group element and span nonmembership.
The algebra does not use pairings or a hash oracle. -/
namespace Foundations.ThresholdGapDH
open ThresholdGapSpan ThresholdFeldmanSharing ThresholdElGamalFull
variable {q t : ℕ} [Fact q.Prime] {M G : Type} [Fintype M] [DecidableEq M] [CommGroup G]

def exponent (μ : Fin t → ZMod q) (ν : M → ZMod q) (v : MatrixRow (ZMod q) M t) :=
  ∑ m, ∑ j, v m j * μ j * ν m

def evaluate (g : G) (μ : Fin t → ZMod q) (ν : M → ZMod q) (v : MatrixRow (ZMod q) M t) :=
  power g (exponent μ ν v)

theorem reply (g : G) (hg : g^q=1) (μ : Fin t → ZMod q) (ν : M → ZMod q) (m : M) (x : ZMod q) :
    evaluate g μ ν (row m x) = power (power g (ν m)) (share μ x) := by
  have hr : exponent μ ν (row m x)=ν m * share μ x := by
    unfold exponent
    rw [Finset.sum_eq_single m]
    · simp [row,share,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
    · intro j _ h; simp [row,h]
    · simp
  have hn (a : ℕ) : g^(a%q)=g^a := by
    conv_rhs => rw [← Nat.mod_add_div a q,pow_add,pow_mul,hg,one_pow,mul_one]
  simp [evaluate,hr,power,ZMod.val_mul,hn,pow_mul]

def wins (g : G) (μ : Fin t → ZMod q) (ν : M → ZMod q)
    (log : List (MatrixRow (ZMod q) M t)) (v : MatrixRow (ZMod q) M t) (z : G) :=
  z=evaluate g μ ν v ∧ v ∉ Submodule.span (ZMod q) {u | u∈log}

theorem extract (g : G) (hg : g^q=1) (μ : Fin t → ZMod q) (ν : M → ZMod q) (m : M)
    (log : List (M × ZMod q)) (L : Finset (ZMod q)) (hz : 0∉L) (ht : L.card<t)
    (hlog : ∀ x, (m,x)∈log → x∈L) (z : G) (good : z=power (power g (ν m)) (share μ 0)) :
    wins g μ ν (log.map (fun s => row s.1 s.2)) (row m 0) z := by
  refine ⟨good.trans (reply g hg μ ν m 0).symm,?_⟩
  have eq : {v : MatrixRow (ZMod q) M t | v∈log.map (fun s => row s.1 s.2)} =
    (fun s : M × ZMod q => row s.1 s.2) '' {s | s∈log} := by ext; simp
  rw [eq]
  exact outside m L hz ht _ hlog

end Foundations.ThresholdGapDH
