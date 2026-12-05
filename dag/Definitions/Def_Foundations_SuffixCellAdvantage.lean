import Definitions.Def_Foundations_SuffixQueryCoefficient
import Definitions.Def_Foundations_SuffixPlantedSlot

/-! # The Q(L+1) coefficient in the cascade batch collision game (Corollary 7.5)
Each cell has its own compiled base-PRF tester. A common advantage bound for
these testers suffices, with no rounding of either coordinate. -/
namespace Foundations.SuffixCellAdvantage
open SigabaNeo Cslib Cascade NMAC SuffixQueryCoefficient
open PublicPacketCost HashExtensionBlock CommonSuffixBound HashExtensionPair CommonSuffixMachine
attribute [local irreducible] SuffixPlantedSlot.machine FixedScheduleMachine.scan
noncomputable def tester := SuffixPlantedSlot.machine
noncomputable def advantage (p : PRF.Params) (f : Impl PRF.sig) (B : Machine 1) :=
  |outputsOne (PRF.prfExp p (PRF.realFun p f) B)-outputsOne (PRF.prfExp p (PRF.idealFun p) B)|
theorem law_adv (x : Args) (F : List Bool → List Bool → List Bool) (hc : Computes (prfP x.s x.k x.n) x.f F)
    (hw : PRF.WellFormed (prfP x.s x.k x.n) x.f) (j i : ℕ) (hj : j<x.ell)
    (B : Machine 1) (single : ∀ V : List Bool → List Bool, (∀ q : List Bool,q.length=x.n → (V q).length=x.k) →
      (B.runWith (PRF.evalOracle x.n fun z => PMF.pure (V z)) (PRF.paramsWord (prfP x.s x.k x.n)) ()).map Prod.fst =
        redOut (prfP x.s x.k x.n) x.ell x.s' F x.A j i V) :
    let p := prfP x.s x.k x.n
    |mass (mix p x.ell x.s' F x.A j i)-mass (mix p x.ell x.s' F x.A j (i+1))|=
      advantage p x.f B := by
  let p := prfP x.s x.k x.n
  have hV (k q : List Bool) (hk : k.length=x.k) (hq : q.length=x.n) : (F k q).length=x.k := by
    apply hw k q hk hq
    rw [hc k q hk hq];simp
  have r : (PRF.prfExp p (PRF.realFun p x.f) B).map Prod.fst=mix p x.ell x.s' F x.A j i := by
    rw [←real_step p x.ell x.s' F x.A j i hj,GGM.prfExp_map,PRF.realFun,PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro k hk
    have hl := BitString.length_of_mem_support_uniformList hk
    simp only [Function.comp_apply]
    rw [←single (F k) (fun q hq => hV k q hl hq),
      GGM.evalOracle_congr p.inLen (fun q hq => hc k q hl hq)]
    all_goals rfl
  have u : (PRF.prfExp p (PRF.idealFun p) B).map Prod.fst=mix p x.ell x.s' F x.A j (i+1) := by
    rw [←ideal_step p x.ell x.s' F x.A j i hj,GGM.prfExp_map,PRF.idealFun,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext R
    exact single (funOf p R) (fun q _ => PRF.funWord_length _)
  change _ = |outputsOne (PRF.prfExp p _ B)-outputsOne (PRF.prfExp p _ B)|
  rw [GGM.outputsOne_eq,GGM.outputsOne_eq,r,u]
  rfl

theorem adjacent (x : Args) (F : List Bool → List Bool → List Bool) (hc : Computes (prfP x.s x.k x.n) x.f F)
    (hw : PRF.WellFormed (prfP x.s x.k x.n) x.f) (j i : ℕ) (hj : j<x.ell) (hi : i≤I x) :
    let p := prfP x.s x.k x.n
    |mass (mix p x.ell x.s' F x.A j i)-mass (mix p x.ell x.s' F x.A j (i+1))|=
      advantage p x.f (tester x j i) :=
  law_adv x F hc hw j i hj (tester x j i) (SuffixPlantedSlot.law x j i hj hi F hc hw)
end Foundations.SuffixCellAdvantage
