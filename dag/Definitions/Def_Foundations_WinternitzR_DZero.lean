import Definitions.Def_Foundations_WinternitzR_Reduction

/-!
# `ReductionLaw1` is impossible for chains of length `d = 0`

Boneh–Shoup (v0.6), Attack Game 14.1: the challenger answers only an index query `1^j` with
`1 ≤ j ≤ d`. For `d = 0` there is none, so in every run of every adversary `B` the challenger's
state stays `none` (`runWith_iow_none`). The law `ReductionLaw1`
(`Def_Foundations_Winternitz_ReductionOne`) puts the state `some (f x)` in every outcome
(`redJ1_some`). Hence no `B` has the law `ReductionLaw1` when `d = 0`.

`not_reduction_exists_one` refutes the statement of `Foundations.Winternitz.reduction_exists_one`
(which assumes only `n ≥ 1`) at the parameters `λ = 0, n = 1, d = 0, v = 0, N = 0`, `k = t = 0`,
`P = fun _ => []` (into `I_0^0`), with `g = idImpl` (a fixed deterministic machine computing the
identity on `{0,1}^1`, a length-preserving injective `f`) and any forger `A`. The corrected
statement, with `0 < d`, is `WinternitzR.reduction_exists_one_pos`
(`Def_Foundations_WinternitzR_Reduction`); the security theorem only needs `d ≥ 1`.
-/

set_option linter.unusedSectionVars false

namespace Foundations.WinternitzR

open SigabaNeo Cslib Foundations.Winternitz Foundations.Glue

/-- The counterexample parameters: `n = 1`, `d = 0`, no chains, no message bits. -/
def p0 : Params := { secBits := 0, len := 1, iters := 0, msgLen := 0, chains := 0 }

/-- The identity on short words, as a word function of `F`'s input `⟨pw, x⟩`. -/
noncomputable def idF (w : List Bool) : List Bool := encodeTuple [(decL w).getD 1 []]

/-- The bound on the inputs of the identity machine. -/
def idL : ℕ := (encodeTuple [IterOneWay.paramsWord (owParams 0 p0), [false]]).length

/-- **An implementation of `f = id`** on `{0,1}^1`. -/
noncomputable def idImpl : Impl IterOneWay.sig where
  machine _ := fixM idL idF []
  deterministic _ _ := deterministic_fixM _ _ _

theorem computes_id : Lamport.Computes (owParams 0 p0) idImpl id := by
  intro x hx
  unfold IterOneWay.eval
  rw [out1_eq_map _ _ rfl]
  show ((fixM idL idF []).run _).map _ = _
  rw [run_fixM_of_le]
  · simp [idF, decL_encodeTuple, PRFMAC.dec1_encodeTuple_single]
  · rw [idL, PRFMAC.length_two, PRFMAC.length_two]
    simp only [owParams, p0] at hx
    simp [hx]

/-- With `d = 0`, the challenger's state stays `none`. -/
theorem runWith_iow_none (g : Impl IterOneWay.sig) (B : Machine 1) (k n : ℕ) :
    ∀ r ∈ (B.runWith (IterOneWay.iowOracle { secBits := k, len := n, iters := 0 } g)
      (IterOneWay.paramsWord { secBits := k, len := n, iters := 0 }) none).support,
      r.2 = none := by
  set O := IterOneWay.iowOracle { secBits := k, len := n, iters := 0 } g
  have hO : ∀ q s, O q ((fun _ => none) s) = (O q s).map (fun x => (x.1, (fun _ => none) x.2)) := by
    intro q s
    have hI : ¬ IterOneWay.IsIndex { secBits := k, len := n, iters := 0 } q.2 := by
      intro hI
      obtain ⟨-, h1, h2⟩ := hI
      exact absurd (le_trans h1 h2) (by simp)
    cases s with
    | none => simp [O, IterOneWay.iowOracle, hI]
    | some y => simp [O, IterOneWay.iowOracle, hI]
  have h := OneShot.runWith_relabel O O (fun _ : Option (List Bool) => (none : Option (List Bool)))
    hO (B.machine.runOracle B.time (IterOneWay.paramsWord { secBits := k, len := n, iters := 0 }))
      none
  intro r hr
  unfold Machine.runWith at hr
  rw [h, PMF.mem_support_map_iff] at hr
  obtain ⟨x, -, rfl⟩ := hr
  rfl

/-- Every outcome of `ReductionLaw1` has the state `some (f x)`. -/
theorem redJ1_some (p : Params) (f : List Bool → List Bool) (P : List Bool → List ℕ)
    (ρ : PMF ℕ) (A : Machine 1) :
    ∀ r ∈ (ρ.bind (redJ1 p f P A)).support, r.2 ≠ none := by
  intro r hr
  simp only [PMF.mem_support_bind_iff, redJ1, PMF.mem_support_map_iff] at hr
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hr
  simp

/-- **The statement of `Foundations.Winternitz.reduction_exists_one` is false** (at `d = 0`). -/
theorem not_reduction_exists_one :
    ¬ ∀ (p : Winternitz.Params) (k t : ℕ) (P : List Bool → List ℕ)
      (_ : Winternitz.IntoRange p.msgLen p.iters p.chains P) (_ : 0 < p.len),
      ∃ F : ℕ, ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
        Lamport.Computes (Winternitz.owParams k p) g f → Winternitz.LenPres p.len f →
        Winternitz.InjOn p.len f →
        ∀ A : Machine 1, ∃ B : Machine 1,
          Winternitz.ReductionLaw1 p (Winternitz.owParams k p) g f P
            (NumberKit.expSampler (p.chains * p.iters) t) A B ∧
          B.cost ≤ F * IterOneWay.cost g ^ 6 * A.cost := by
  intro h
  obtain ⟨F, hF⟩ := h p0 0 0 (fun _ => []) (fun m _ => ⟨rfl, fun i hi => absurd hi (by simp [p0])⟩)
    (by simp [p0])
  obtain ⟨B, hB, -⟩ := hF idImpl id computes_id (fun x hx => hx) (fun x x' _ _ e => e)
    (QFetch.kit.F 0 [] 0 (fixM 0 id []))
  unfold ReductionLaw1 at hB
  obtain ⟨r, hr⟩ := (PMF.support_nonempty
    (B.runWith (IterOneWay.iowOracle (owParams 0 p0) idImpl) (IterOneWay.paramsWord (owParams 0 p0))
      none))
  have h1 := runWith_iow_none idImpl B 0 1 r hr
  rw [hB] at hr
  exact redJ1_some _ _ _ _ _ r hr h1

end Foundations.WinternitzR
