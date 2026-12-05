import Definitions.Def_Foundations_AdaptiveOTWrongKey
import Definitions.Def_Foundations_CipherFixedQuery
import Definitions.Def_Foundations_CramerShoup_Kit

/-! Boneh–Shoup §11.6.4. Index privacy composes for adaptive randomized
choices sharing an index-independent OPRF sender-view simulator. For a
designated unopened item under independent ideal-function keys, the only
message-dependent field is one symmetric challenge ciphertext. Its concrete
bound charges the complete decision machine conditional on other item coins. -/
namespace Foundations.AdaptiveOTSessions
open SigabaNeo Cslib
open scoped ENNReal
variable {n : ℕ}

noncomputable def senderStep {X : Type} (choose : X → PMF (Fin n))
    (view : Fin n → X → PMF X) (x : X) := (choose x).bind (fun i => view i x)

theorem sender_privacy {X : Type} (choose₀ choose₁ : X → PMF (Fin n))
    (view : Fin n → X → PMF X) (sim : X → PMF X) (ε : ℝ≥0∞)
    (h : ∀ i x, Probability.CloseTo (view i x) (sim x) ε) (T : ℕ) (x : X) :
    Probability.CloseTo (sessions (senderStep choose₀ view) T x)
      (sessions (senderStep choose₁ view) T x) (T*ε+T*ε) := by
  have one (pick : X → PMF (Fin n)) (x : X) :
      Probability.CloseTo (senderStep pick view x) (sim x) ε := by
    rw [senderStep,← PMF.bind_const (pick x) (sim x)]
    exact Probability.CloseTo.bind_right _ fun i _ => h i x
  exact (adaptive_loss _ _ ε (one choose₀) T x).trans (adaptive_loss _ _ ε (one choose₁) T x).symm

noncomputable def hidden {S : Type} (p : Cipher.Params) (I : Impl Cipher.sig)
    (side : PMF S) (test : S → Machine) (m : W) :=
  side.bind fun s => (Cipher.cipherLaw p I m).bind (test s).run

theorem unopened_bits {S : Type} (p : Cipher.Params) (I : Impl Cipher.sig)
    (h : Cipher.SemanticallySecure p I) (m v : W) (hm : Cipher.IsMsg p m)
    (hv : Cipher.IsMsg p v) (hl : m.length=v.length) (side : PMF S) (test : S → Machine)
    (B : ℕ) (hb : ∀ s∈side.support, (test s).cost≤B) :
    |prob (hidden p I side test m) (· = [true]) - prob (hidden p I side test v) (· = [true])| ≤
    Real.sqrt ((CipherFixedQuery.factor I m.length : ℝ)*B/2^p.secBits) := by
  unfold hidden prob
  apply CSKit.abs_outer_bind_sub_le
  intro s hs
  have hh := CipherFixedQuery.pointwise p I h m v hm hv hl (test s)
  have eq (z : W) :
      (((Cipher.cipherLaw p I z).bind (test s).run).toOuterMeasure {w | w=[true]}).toReal =
      (test s).acceptProb (Cipher.cipherLaw p I z) := by
    unfold Machine.acceptProb
    rw [show {w : W | w=[true]} = {[true]} by rfl,PMF.toOuterMeasure_apply_singleton]
  rw [eq,eq]
  apply hh.trans
  gcongr
  exact_mod_cast hb s hs

end Foundations.AdaptiveOTSessions
