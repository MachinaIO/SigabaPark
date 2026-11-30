import Definitions.Def_Foundations_PasswordID
import Definitions.Def_Foundations_NumberKit

open Foundations SigabaNeo

theorem solution
    (n bits : ℕ) (hash : Machine) (digest : List Bool → List Bool)
    (hh : ∀ w : List Bool, w.length = n → hash.run w = PMF.pure (digest w))
    (hard : (PasswordID.inversion n digest).HardAt bits) (A : Machine) :
    (PasswordID.direct n hash A true).toReal = (PasswordID.inversion n digest).gain A ∧
    WinBits bits A.cost (PasswordID.direct n hash A true).toReal := by
  classical
  have eq : (PasswordID.direct n hash A true).toReal = (PasswordID.inversion n digest).gain A := by
    simp only [PasswordID.direct, PasswordID.inversion, Problem.gain, Machine.solveProb]
    rw [PMF.bind_apply, NumberKit.tsum_map_mul _ _ (fun z : List Bool × Set (List Bool) => (A.run z.1).toOuterMeasure z.2)]
    congr 1
    apply tsum_congr
    intro pw
    by_cases hp : pw ∈ (uniformWord n).support
    · rw [hh _ (Cslib.BitString.length_of_mem_support_uniformList hp), PMF.pure_bind,
        PMF.bind_apply, PMF.toOuterMeasure_apply]
      congr 1
      apply tsum_congr
      intro w
      by_cases hl : w.length = n
      · by_cases he : digest w = digest pw <;>
          simp [PasswordID.verify, hl, hh w hl, PMF.pure_apply, Set.indicator, he]
      · simp [PasswordID.verify, hl, PMF.pure_apply, Set.indicator]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hp, zero_mul, zero_mul]
  exact ⟨eq, eq.symm ▸ hard A⟩
