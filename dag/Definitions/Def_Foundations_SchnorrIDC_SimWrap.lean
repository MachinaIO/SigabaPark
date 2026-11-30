import Definitions.Def_Foundations_SchnorrIDC_SimOracle

/-!
# Schnorr identification, eavesdropping: the simulating impersonator from its handler routines

Boneh–Shoup (v0.6), Theorem 19.3 (p. 761). Given forwarding handler routines `Hf` realizing the
joint oracle `ojS` of `Def_Foundations_SchnorrIDC_SimOracle` (the content of the open node
`Foundations.SchnorrID.simRoutines_exist`), the direct impersonator is

  `B = InlineFwd.fwdMachine Hf (InSubmit.submit A (nIn P p)) [false] Q (lAns P ℓ)`:

`A` hands its input `x = (params, g^α)` to the handlers on a fifth channel
(`Def_Foundations_InputSubmit`), then runs with its transcript requests answered by the routine
of channel `0` (a draw of `tr x = simTr α`) and its other queries forwarded to `B`'s challenger.

**Result** (`simWrapperL_of_routines`): `SimWrapperL P p ℓ t impl (47 Kr) (er + 1)` when the
routines' inlining factor is at most `Kr (w + ℓ + t + λ + 1)^er`: the cost of `B` is at most
`Kr X^er · (2 nIn + 39) · cost A` (`cost_fwdMachine_le`, `cost_submit_le`) with
`nIn = 4 λ + 2 w + 4` (`nIn_val`), so `2 nIn + 39 ≤ 47 X`; the winning probability of `B` is,
by `runWith_fwdMachine` and `runWith_submit`, that of `A` against `ojR` from `((false, x), {})`,
at least that of `A` against `osim` (`win_le_ojR`).
-/

namespace Foundations
namespace SchnorrID

open SigabaNeo DLog NumberKit Schnorr Cslib
open scoped ENNReal

/-- The constant of the wrapper's cost over that of the routines. -/
def wrapK : ℕ := 47

theorem subFactor_nIn_le (P : ZpParams) (p : ID.Params) (ℓ t : ℕ) :
    InSubmit.subFactor (nIn P p) ≤ wrapK * (P.width + ℓ + t + p.secBits + 1) := by
  rw [InSubmit.subFactor, nIn_val, wrapK]
  omega

/-- **The simulator wrapper from its handler routines.** -/
theorem simWrapperL_of_routines {P : ZpParams} {p : ID.Params} {ℓ t : ℕ} {impl : Impl ID.sig}
    (hl : LawsC P p ℓ t impl) {Kr er m Q : ℕ} (Hf : Fin 5 → Relay.FwdRoutine (m + 3) 3)
    (tr : List Bool → PMF (List Bool)) (hQ : ∀ o, (Hf o).time ≤ Q)
    (hfac : InlineFwd.fwdFactor0 Hf Q (lAns P ℓ) 1 * InlineFwd.wsFactor 1 ≤
      Kr * (P.width + ℓ + t + p.secBits + 1) ^ er)
    (htrL : ∀ x, ∀ w ∈ (tr x).support, w.length ≤ lAns P ℓ)
    (htr : ∀ α, α < P.q → tr (encodeTuple [ID.paramsWord p, vkOf P α]) = simTr P ℓ t α)
    (hruns : ∀ (τ : Type) (O' : Fin 3 × List Bool → StateT τ PMF (List Bool)) (o : Fin 5)
      (b : List Bool) (s : SimSt), s.2.length ≤ nIn P p + 1 →
      Relay.FwdRuns O' (Hf o) (Inline.layout b [] (encSt s))
        (fun u => (ojS P p ℓ tr O' (o, b) (s, u)).map
          fun r => (Inline.layout b r.1 (encSt r.2.1), r.2.2))) :
    SimWrapperL P p ℓ t impl (wrapK * Kr) (er + 1) := by
  intro A
  set X := P.width + ℓ + t + p.secBits + 1 with hX
  set Ap := InSubmit.submit A (nIn P p) with hAp
  refine ⟨InlineFwd.fwdMachine Hf Ap [false] Q (lAns P ℓ), ?_, fun α hα => ?_⟩
  · have h1 := InlineFwd.cost_fwdMachine_le Hf Ap [false] Q (lAns P ℓ)
    have h2 := InSubmit.cost_submit_le A (nIn P p)
    have h3 := subFactor_nIn_le P p ℓ t
    have hl1 : ([false] : List Bool).length = 1 := rfl
    rw [hl1] at h1
    calc (InlineFwd.fwdMachine Hf Ap [false] Q (lAns P ℓ)).cost
        ≤ (InlineFwd.fwdFactor0 Hf Q (lAns P ℓ) 1 * InlineFwd.wsFactor 1) * Ap.cost := h1
      _ ≤ (Kr * X ^ er) * (InSubmit.subFactor (nIn P p) * A.cost) := Nat.mul_le_mul hfac h2
      _ ≤ (Kr * X ^ er) * ((wrapK * X) * A.cost) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = wrapK * Kr * A.cost * X ^ (er + 1) := by ring
  · set x := encodeTuple [ID.paramsWord p, vkOf P α] with hx
    have hxl : x.length = nIn P p := nIn_eq p α
    set O' := odir p impl (vkOf P α) (sc P α)
    have hB : (InlineFwd.fwdMachine Hf Ap [false] Q (lAns P ℓ)).runWith O' x {} =
        (Ap.runWith (ojS P p ℓ tr O') x ((false, []), {})).map fun r => (r.1, r.2.2) :=
      InlineFwd.runWith_fwdMachine Hf Ap [false] Q (lAns P ℓ) O' encSt
        (fun s : SimSt => s.2.length ≤ nIn P p + 1) (ojS P p ℓ tr O') hQ
        (fun o b s _ hs => hruns _ O' o b s hs)
        (fun o b s u _ hs r hr => ojS_inv tr htrL O' o b s u hs r hr)
        (false, []) (by simp) rfl x {}
    have hA : Ap.runWith (ojS P p ℓ tr O') x ((false, []), {}) =
        A.runWith (ojR P p ℓ impl tr α) x ((false, x), {}) := by
      rw [hAp, InSubmit.runWith_submit A (nIn P p) _ x hxl, ojS_four, PMF.pure_bind]
      simp only [List.take_of_length_le (show x.length ≤ nIn P p + 1 by omega)]
      rfl
    have hw : winAt P p impl (InlineFwd.fwdMachine Hf Ap [false] Q (lAns P ℓ)) α =
        ((ProbOracleComp.runWith (ojR P p ℓ impl tr α) (progOf4 p A (vkOf P α))
          ((false, x), {})).map fun r => (r.1, r.2.2)).toOuterMeasure {x | x.2.won = true} := by
      rw [winAt]
      have e1 : ProbOracleComp.runWith O' (progOf p (InlineFwd.fwdMachine Hf Ap [false] Q
          (lAns P ℓ)) (vkOf P α)) {} =
          (InlineFwd.fwdMachine Hf Ap [false] Q (lAns P ℓ)).runWith O' x {} := rfl
      rw [e1, hB, hA]
      rfl
    rw [hw]
    exact win_le_ojR hl α tr x (htr α hα) (progOf4 p A (vkOf P α))

end SchnorrID
end Foundations
