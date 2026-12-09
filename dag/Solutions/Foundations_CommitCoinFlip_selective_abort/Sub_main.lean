import Definitions.Def_Foundations_CipherWordTest
import Definitions.Def_Foundations_Commitment

open Foundations SigabaNeo Cslib.Probability.PMF CipherFixedQuery

theorem solution (p : Commitment.Params) (im : Impl Commitment.sig)
    (hc : Commitment.Correct p im) (hm : Commitment.IsMsg p [false]) (want : Bool) :
    let gate := eqTest [want] 1
    let game := (Commitment.setup p im).bind fun pp =>
      (Commitment.commit p im pp [false]).bind fun co =>
      (uniformOfFintype Bool).bind fun b =>
      (gate.run [b]).bind fun decision =>
      if decision = [true] then
        (Commitment.verify p im pp [false] co.1 co.2).map fun ok => if ok then some b else none
      else PMF.pure none
    gate.cost ≤ eqBudget 1 1 ∧
      game (some want) = 1/2 ∧ game none = 1/2 ∧ game (some (!want)) = 0 := by
  intro gate game
  refine ⟨eq_cost [want] 1,?_⟩
  let fair := uniformOfFintype Bool
  have g : game = fair.map (fun b => if b = want then some b else none) := by
    change ((Commitment.setup p im).bind _) = _
    rw [← PMF.bind_const (Commitment.setup p im) (fair.map _)]
    apply bind_congr_on_support
    intro pp hp
    rw [PMF.bind_comm]
    apply bind_congr_on_support
    intro b _
    change ((Commitment.commit p im pp [false]).bind _) = _
    by_cases hb : b = want
    · subst b
      have he : Commitment.openLaw p im pp [false] = PMF.pure true := by
        ext v
        cases v
        · have hs := (PMF.apply_eq_one_iff _ _).mp (hc pp _ hp hm)
          simpa [PMF.pure_apply] using
            ((PMF.apply_eq_zero_iff _ false).2 (by rw [hs]; decide))
        · simpa using hc pp _ hp hm
      have step : ((Commitment.commit p im pp [false]).bind fun co =>
          (gate.run [want]).bind fun d => if d = [true] then
            (Commitment.verify p im pp [false] co.1 co.2).map fun ok => if ok then some want else none
            else PMF.pure none) =
          (Commitment.openLaw p im pp [false]).map (fun ok => if ok then some want else none) := by
        simp [gate,eq_run,Commitment.openLaw,PMF.map_bind]
      rw [step,he]
      simp
    · simp [gate,eq_run,hb]
  rw [g]
  cases want <;> norm_num [PMF.map_apply,tsum_bool,fair,uniformOfFintype_apply]
