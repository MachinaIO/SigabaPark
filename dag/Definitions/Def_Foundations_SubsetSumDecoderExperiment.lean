import Definitions.Def_Foundations_SubsetSumFiniteSearch
import Definitions.Def_Foundations_SubsetSumListMachine

/-! The finite search experiment runs the list machine on predictor replies
and checks its output against the original image. -/
namespace Foundations.SubsetSumDecoderExperiment
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Cslib.Probability.PMF Cslib.Crypto Cslib.Crypto.GoldreichLevin Turing
open SubsetSumProjection SubsetSumDecoder SubsetSumDyadic
variable {n q : ℕ} [NeZero q] {Ω : Type} [Fintype Ω]

def bits (n : ℕ) (w : List Bool) : BitString n := fun i => w[i.val]?.getD false
theorem bits_ofFn (x : BitString n) : bits n (List.ofFn x)=x := by
  funext i; simp [bits,i.isLt]

noncomputable def run (w k : ℕ) (D : Ω → Instance n q → Bool) (C : PMF (Coins n q Ω))
    (a : Weights n q) : PMF Bool :=
  (uniformOfFintype (BitString n)).bind fun x =>
    let y := BitString.SubsetSum.hash a x
    (uniformOfFintype Bool).bind fun flip => C.bind fun c =>
    (uniformOfFintype (Fin k → BitString n)).bind fun masks =>
    let P := fun r => pred D a y c (bits n r) ^^ flip
    let rs := List.ofFn fun j => List.ofFn (masks j)
    ((SubsetSumListMachine.machine w n q k).run
      (MultiTapeTM.frame (SubsetSumBallots.ballots P n k rs).flatten ++
        (toBits w y.val ++ SubsetSumVerifyTape.weights w a))).map
          (fun out => BitString.SubsetSum.hash a (bits n out) == y)

theorem law (w k : ℕ) (hw : 2*q≤2^w) (D : Ω → Instance n q → Bool) (C : PMF (Coins n q Ω))
    (a : Weights n q) : run w k D C a = experiment C D k a := by
  unfold run experiment inversionExperiment invertSigned invert invertFixed
  simp only [Cslib.Probability.PMF.monad_bind_eq_bind,PMF.bind_bind,PMF.bind_map,
    Function.comp_apply,SubsetSumListMachine.law hw,PMF.pure_map,bits_ofFn]
  rfl

end Foundations.SubsetSumDecoderExperiment
