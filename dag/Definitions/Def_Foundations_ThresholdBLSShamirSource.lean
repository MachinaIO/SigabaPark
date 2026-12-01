import Definitions.Def_Foundations_ThresholdBLSShamirTable
import Definitions.Def_Foundations_ThresholdBLSShamirProduct
import Definitions.Def_Foundations_ThresholdBLSPrefix

/-! Theorem 22.4 with source-selected Shamir dimensions and unrestricted first-stage machines. -/
namespace Foundations.ThresholdBLSShamirSource
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity
open ThresholdBLSShamirDomain ThresholdBLSOracle Cslib.Crypto.Protocols.SecretSharing
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W)

noncomputable def select (A : Adversary) (input : W) :=
  A.select.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) A.select.time input

noncomputable def round (A : Adversary) (Q : ℕ) (c : Choice) : PMF (BLSMarking.Transcript M) :=
  if h : c.d<c.n ∧ c.n<P.val.q then
    if c.d<c.coalition.card then PMF.pure none else
      game P code (ThresholdBLSShamir.matrix P (params P h.1 h.2))
        (fun ss => encodeTuple (List.ofFn ss)) c.coalition (client P A c) Q
  else PMF.pure none

noncomputable def experiment (A : Adversary) (cap : Limits) (input : W) (Q : ℕ) :=
  (start A cap input).bind (Option.elim' (PMF.pure none) (round P code A Q))

/-- The source returns the losing transcript whenever d ≥ n or n ≥ q.
The book's Shamir parameters always satisfy d < n < q. -/
theorem abort (A : Adversary) (c : Choice) (Q : ℕ) (bad : c.n≤c.d ∨ P.val.q≤c.n) :
    round P code A Q c=PMF.pure none := by
  rw [round,dite_eq_right (by omega)]

private theorem invalid_wire : decodeArgs 2 []=none := by
  unfold decodeArgs
  apply dite_eq_right
  rintro ⟨xs,len,eq⟩
  cases xs with
  | nil => simp at len
  | cons x xs =>
    have := congrArg List.length eq
    simp [encodeTuple_cons] at this

theorem ordinary_abort (Q : ℕ) : ordinary P code Q (fun _ => pure [])=PMF.pure none := by
  simp [ordinary,ProbOracleComp.runWith_pure,BLSForgery.finish,invalid_wire]

noncomputable def branch (A : Adversary) (c : Choice) : W → ProbOracleComp Spec W :=
  if h : c.d<c.n ∧ c.n<P.val.q then
    if hk : c.d<c.coalition.card then (fun _ => pure []) else
      let p := params P h.1 h.2
      let deny : ¬Shamir.authorized p c.coalition := by
        change ¬ c.d+1≤c.coalition.card
        omega
      reduction P (ThresholdBLSShamir.matrix P p) (fun ss => encodeTuple (List.ofFn ss))
        c.coalition (ThresholdBLSShamirProduct.direction P p c.coalition deny) (client P A c)
  else (fun _ => pure [])

theorem branch_law (A : Adversary) (c : Choice) (Q : ℕ) :
    ordinary P code Q (branch P A c)=round P code A Q c := by
  by_cases h : c.d<c.n ∧ c.n<P.val.q
  · by_cases hk : c.d<c.coalition.card
    · simpa [branch,round,h,hk] using ordinary_abort P code Q
    · simp only [branch,round,dite_eq_left h,dite_eq_right hk,ite_eq_right hk]
      apply reduction_law
      intro i
      exact ThresholdBLSShamirProduct.hidden P (params P h.1 h.2) c.coalition _ i.val i.property
  · simpa [branch,round,h] using ordinary_abort P code Q

noncomputable def simulator (A : Adversary) (cap : Limits) (input : W) :=
  ThresholdBLSPrefix.chooseClient (select A input) (fun raw => (parse cap raw).elim
    (fun _ => pure []) (branch P A))

/-- Theorem 22.4 at the oracle-program level. A malformed first-stage output, d ≥ n,
or n ≥ q gives the canonical losing transcript. The book's Shamir parameters always
satisfy d < n < q. This equality includes all first-stage outcomes and signing quotas. -/
theorem law (A : Adversary) (cap : Limits) (input : W) (Q : ℕ) :
    ordinary P code Q (simulator P A cap input)=experiment P code A cap input Q := by
  rw [simulator,ThresholdBLSPrefix.mix,experiment,start,PMF.bind_map]
  apply congrArg (PMF.bind (A.select.run input))
  funext raw
  cases h : parse cap raw with
  | none => simpa [Function.comp_def,h] using ordinary_abort P code Q
  | some c => simpa [Function.comp_def,h] using branch_law P code A c Q

end Foundations.ThresholdBLSShamirSource
