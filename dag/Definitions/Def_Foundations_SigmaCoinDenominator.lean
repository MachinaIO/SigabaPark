import SigabaNeoStd.Machines.FromPTM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import Mathlib.Tactic

/-! # Exact challenge and nonce sampling by a clocked machine

The protocol laws in Boneh–Shoup §20.2.1 and §20.4.2 use uniform finite laws.
A machine with a worst-case clock has only a power of two possible full coin
strings, including coins after early halting. Decoding its output cannot alter
this divisibility restriction. -/
namespace Foundations.SigmaCoinDenominator
open SigabaNeo Cslib Turing MultiTapeMachine
open scoped ENNReal

private def forget (M : Machine) : MultiTapePTM M.tapes Bool (Fin M.states) where
  initial := M.machine.initial
  tr q a w _ b :=
    match M.machine.tr q a w Fin.elim0 b with
    | .step op _ _ => .step op Empty.elim Empty.elim
    | .query i _ => i.elim0

private theorem recover (M : Machine) :
    ptmToFin (forget M) (Equiv.refl _) = M.machine := by
  cases M with
  | mk k q m t =>
    cases m with
    | mk initial tr =>
      dsimp only [ptmToFin,forget,Equiv.refl_symm,Equiv.refl_apply]
      congr 1
      funext s a w o b
      have ho : o = Fin.elim0 := funext fun i => i.elim0
      subst o
      cases h : tr s a w Fin.elim0 b with
      | step op sy mv =>
        have hs : sy = Fin.elim0 := funext fun i => i.elim0
        have hm : mv = Fin.elim0 := funext fun i => i.elim0
        subst sy; subst mv
        cases op; simp [ptmAction]
      | query i _ => exact i.elim0

theorem law (M : Machine) (x : List Bool) : ∃ f : List Bool → List Bool,
    M.run x = (BitString.uniformList M.time).map f := by
  let m := forget M
  refine ⟨fun coins => m.runClosedCoins coins x,?_⟩
  rw [← MultiTapePTM.eval_runClosed_eq_map_coins]
  unfold Machine.run MultiTapePTM.runClosed
  rw [← recover M]
  simp only [MultiTapePTM.run,MultiTapePTM.runFrom]
  rw [ptmToFin_initialConfig,ptmToFin_runConfigFrom,Functor.map_map]; rfl

theorem atom {V : Type} (M : Machine) (x : List Bool) (read : List Bool → V) (v : V) :
    ∃ n : ℕ, ((M.run x).map read) v = (n : ℝ≥0∞) / 2^M.time := by
  classical
  obtain ⟨f,h⟩ := law M x
  rw [h,PMF.map_comp]
  exact ⟨_,BitString.uniformList_map_apply _ _ _⟩

theorem divisor {V : Type} [Fintype V] [Nonempty V] (M : Machine) (x : List Bool)
    (read : List Bool → V) (h : (M.run x).map read = Probability.PMF.uniformOfFintype V) :
    Fintype.card V ∣ 2^M.time := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨n,hn⟩ := atom M x read v
  rw [h,Probability.PMF.uniformOfFintype_apply] at hn
  have er := congrArg ENNReal.toReal hn
  simp only [ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_div,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat] at er
  have hc : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have he : (2:ℝ)^M.time = Fintype.card V*n := by
    field_simp at er
    linarith
  exact ⟨n,by exact_mod_cast he⟩

theorem no_ternary (M : Machine) (x : List Bool) (read : List Bool → Fin 3) :
    (M.run x).map read ≠ Probability.PMF.uniformOfFintype (Fin 3) := by
  intro h
  have hd := divisor M x read h
  rw [Fintype.card_fin] at hd
  exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

end Foundations.SigmaCoinDenominator
