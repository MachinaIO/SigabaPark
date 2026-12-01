import Definitions.Def_Foundations_ThresholdRSASplitGame

/-! Explicit resource certificate for the same ordinary adversary that
witnesses the two-server left/right reduction. The signed mask affects no
stage bound. The symmetric body contributes its actual machine cost. -/
namespace Foundations.ThresholdRSASplitSecurity
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing ShamirRoot RSAHashWires
open ThresholdRSASplitPayload ThresholdRSASplitAdaptive ThresholdRSASplitGame
variable {n : ℕ} [NeZero n]

noncomputable def budget (rp : RSA.Params) (n b e L : ℕ) [NeZero n] (F : Machine) :=
  500000*NaorCommitment.Tapes.compiledBound L (4*L+1)*
    (500000*RSAHashWires.bound L (2*e+2*L+5)*(∑ i : Fin 2,(ThresholdRSASplitSample.service rp n b e L i F).bound))

theorem local_bound (rp : RSA.Params) (b e L : ℕ) (i : Fin 2) (z : ℤ) (F : Machine) :
    (localM rp n b e L i z F).cost≤budget rp n b e L F := by
  have lfree : ∀ m,(padP m).LoopFree := by intro m;induction m with
    | zero => trivial
    | succ m ih => exact ⟨⟨trivial,trivial⟩,trivial,ih⟩
  have count : ∀ m,pcount (padP m)=4*m+1 := by
    intro m;induction m with
    | zero => rfl
    | succ m ih => simp [padP,pcount,ih];omega
  have hp := NaorCommitment.Tapes.compile_cost (padP L) (lfree L) L
  rw [count] at hp
  have len : (design L e z).length=2*e+2*L+5 := by
    simp [design,keyFields,encodeTuple_cons,encodeTuple_nil,RSAHashWires.frame,List.length_flatMap,Function.comp_def,List.map_const'];omega
  have hr := RSAHashWires.cost L (design L e z) _ len.le
  have hs := (ThresholdRSASplitSample.service rp n b e L i F).cost.trans
    (Finset.single_le_sum (f:=fun j => (ThresholdRSASplitSample.service rp n b e L j F).bound)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp)
    ((Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hs)))

theorem cost (A : Machine 2) (R : ℕ) (rp : RSA.Params) (b e L : ℕ) (i : Fin 2) (z : ℤ) (F : Machine) :
    (attacker A R rp n b e L i z F).cost≤ThresholdRSAWordCost.overhead A.time R (budget rp n b e L F)*A.cost := by
  let M := localM rp n b e L i z F
  let Z := budget rp n b e L F
  have hf : M.cost≤Z := local_bound ..
  have ht := M.time_le_cost.trans hf
  have hj : NonceTerminalRoutines.span A.time R M≤A.time+R+Z+1 := by unfold NonceTerminalRoutines.span;omega
  apply (ThresholdRSAForward.cost ..).trans
  unfold ThresholdRSAWordCost.overhead NonceTerminalCost.budget NonceSealTape.glueBudget NonceTerminalLocal.localBudget
    NonceTerminalLocal.rawCost NonceSealTape.width
  dsimp only
  change CSM.RedJointCost.factorFor 2 1 * _ ^ 20 * A.cost ≤ CSM.RedJointCost.factorFor 2 1 * _ ^ 20 * A.cost
  gcongr
  unfold NonceSealTape.glueBudget NonceSealTape.width
  gcongr

theorem reduction (A : Machine 2) (rp : RSA.Params) (b d e L : ℕ) (i : Fin 2) (F : Machine)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : n^2<2^e) (key : ∀ y : ZMod n,(y^rp.e)^d=y) :
    ∃ j<n^2, let z : ℤ := (j:ℤ)+1
      (attacker A (cap rp F) rp n b e L i z F).cost≤ThresholdRSAWordCost.overhead A.time (cap rp F) (budget rp n b e L F)*A.cost ∧
      |real (n:=n) A rp d e L i F false-real (n:=n) A rp d e L i F true|≤
      |ordinary (n:=n) A rp b e L i F false z-ordinary (n:=n) A rp b e L i F true z|+2*((d:ℝ)/n^2+A.time*(n/2^b)) := by
  obtain ⟨j,hj,h⟩ := security A rp b d e L i F hw hn he hk key
  exact ⟨j,hj,cost ..,h⟩
end Foundations.ThresholdRSASplitSecurity
