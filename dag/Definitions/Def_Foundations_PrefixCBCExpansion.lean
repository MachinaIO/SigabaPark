import Definitions.Def_Foundations_EncodedPRF
import CslibFrontier.Crypto.Primitives.BlockCipher.CBCMAC
import Definitions.Def_Foundations_Impl_CarterWegman

/-! # CBC-MAC as an adaptive block-oracle program
The reduction starts each message at zero, makes one base-oracle query per
block, and passes the last answer to the original distinguisher. -/
namespace Foundations.PrefixCBCExpansion
open Cslib Crypto SigabaNeo EncodedPRF

abbrev Block (n : ℕ) := Cslib.BitString n

def chain {n : ℕ} (done : Block n → Tree (Block n) (Block n)) :
    List (Block n) → Block n → Tree (Block n) (Block n)
  | [],s => done s
  | b::bs,s => .liftBind (s+b) (fun y => chain done bs y)

def expand {n L : ℕ} : Tree (CBCInput n L) (Block n) → Tree (Block n) (Block n)
  | .pure b => .pure b
  | .liftBind x next => chain (fun y => expand (next y)) (cbcInputBlocks x) 0

theorem chain_law {n : ℕ} (g : Block n → Block n) (done : Block n → Tree (Block n) (Block n))
    (xs : List (Block n)) (s : Block n) :
    let p := transcript g (chain done xs s)
    let q := transcript g (done (cbcMacBlocks g s xs))
    p.1 = q.1 ∧ p.2.length = xs.length+q.2.length := by
  induction xs generalizing s with
  | nil => simp [chain]
  | cons b xs ih =>
    have h := ih (g (s+b))
    refine ⟨h.1,?_⟩
    change (transcript g (chain done xs (g (s+b)))).2.length + 1 =
      (xs.length+1)+(transcript g (done (cbcMacBlocks g (g (s+b)) xs))).2.length
    have eq := h.2
    omega

theorem run {n L : ℕ} (g : Block n → Block n) (a : Tree (CBCInput n L) (Block n)) :
    let p := transcript g (expand a)
    let q := cbcQueryRun (cbcMacFinite g) a
    p.1 = q.1 ∧ p.2.length ≤ L*q.2.length := by
  induction a with
  | pure b => exact ⟨rfl,by change 0 ≤ L*0; simp⟩
  | liftBind x next ih =>
    let v := cbcMacFinite g x
    have h := chain_law g (fun y => expand (next y)) (cbcInputBlocks x) 0
    have i := ih v
    have hl : (cbcInputBlocks x).length ≤ L := by simpa using x.1.isLt
    refine ⟨h.1.trans i.1,?_⟩
    change (transcript g (chain _ _ _)).2.length ≤ L * (_ :: _).length
    rw [h.2,List.length_cons,Nat.mul_succ]
    exact (Nat.add_le_add hl i.2).trans_eq (Nat.add_comm ..)

noncomputable def acceptance {n L : ℕ} (D : PMF (Tree (CBCInput n L) (Block n)))
    (F : PMF (Block n → Block n)) : ℝ :=
  prob (experiment D (F.map cbcMacFinite)) (·=true)

theorem law {n L : ℕ} (D : PMF (Tree (CBCInput n L) (Block n))) (F : PMF (Block n → Block n)) :
    acceptance D F = prob (experiment (D.map expand) F) (·=true) := by
  unfold acceptance experiment
  rw [PMF.bind_map]
  apply congrArg (fun d : PMF Bool => prob d (·=true))
  apply congrArg (PMF.bind F)
  funext g
  rw [PMF.map_comp]
  apply congrArg (fun b => D.map b)
  funext a
  exact (run g a).1.symm

theorem prefix_bound (n L Q : ℕ) (D : PMF (Tree (CBCInput n L) (Block n)))
    (admissible : ∀ a, D a ≠ 0 → CBCAdmissible Q a) (F : PMF (Block n → Block n)) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let w := fun G => prob (experiment (D.map expand) G) (·=true)
    (∀ a, D a ≠ 0 → ∀ g, (transcript g (expand a)).2.length ≤ L*Q) ∧
    |acceptance D F - cbcIdealSuccess n L D| ≤ |w F - w U| + (Q:ℝ)^2*(L:ℝ)^2/2^n := by
  refine ⟨fun a ha g => (run g a).2.trans (Nat.mul_le_mul_left L ((admissible a ha) _).2),?_⟩
  dsimp only
  rw [← law,← law]
  apply (abs_sub_le _ (acceptance D (Probability.PMF.uniformOfFintype (Block n → Block n))) _).trans
  apply add_le_add_right
  have eq : acceptance D (Probability.PMF.uniformOfFintype (Block n → Block n)) = cbcRealSuccess n L D := by
    unfold acceptance experiment
    rw [PMF.bind_map,CarterWegman.prob_true]
    rfl
  rw [eq]
  exact abs_cbcRealSuccess_sub_cbcIdealSuccess_le n Q L D admissible

end Foundations.PrefixCBCExpansion
