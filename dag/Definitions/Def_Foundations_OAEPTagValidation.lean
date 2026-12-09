import Definitions.Def_Foundations_FOCheckedImage
/-! # Adaptive validation of the OAEP+ and SAEP+ checksum
Conditioning on the separate mask functions fixes the seed, message and
claimed tag of a decryption request. A validation-only query contributes
at most one inverse tag-space factor for a coordinate the public has
not queried. Subsequent attempts at that coordinate need no independence
assumption. The query either reads a tag or tests a proposed tag. -/
namespace Foundations.OAEPTagValidation
open Cslib Probability FOFalsePositive FOCheckedImage
open scoped ENNReal
variable {X : Type} [Fintype X] [DecidableEq X]
abbrev Tag (n : ℕ) := Fin n → Bool
abbrev Claim (X : Type) (n : ℕ) := Option (X × Tag n)
def commit {n : ℕ} (x : X) (t : Tag n) : Claim X n := some (x,t)
def key {n : ℕ} (p : Claim X n) : Option X := p.map Prod.fst
noncomputable def coins (n : ℕ) := PMF.uniformOfFintype (Tag n)

theorem spread (n : ℕ) (x : X) (c : Claim X n) :
    (coins n).toOuterMeasure {t | commit x t=c}≤((2:ℝ≥0∞)^n)⁻¹ := by
  cases c with
  | none => simp [commit]
  | some v =>
    obtain ⟨y,t⟩ := v
    by_cases h : x=y
    · subst y
      have eq : {s : Tag n | commit x s=some (x,t)}={t} := by ext s;simp [commit]
      rw [eq,PMF.toOuterMeasure_apply_singleton]
      simp [coins,PMF.uniformOfFintype_apply,Fintype.card_fun]
    · simp [commit,h]

theorem adaptive_validation {α : Type} (n : ℕ)
    (P : OracleComp (Resp (M:=X) (C:=Claim X n) (Tag n)) α)
    (Q : ℕ) (budget : P.IsCostBounded cost Q) (cache : Cache X (Tag n)) :
    CloseTo (checked (coins n) commit key none P cache)
      (((OracleComp.interpret (lazy (coins n) commit key none) P).run cache).map Prod.fst)
      (Q*((2:ℝ≥0∞)^n)⁻¹) :=
  false_positive _ _ _ _ _ (spread n) P Q budget cache

end Foundations.OAEPTagValidation
