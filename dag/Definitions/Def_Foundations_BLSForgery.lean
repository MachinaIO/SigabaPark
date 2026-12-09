import Definitions.Def_Foundations_BLSArithmetic
import Definitions.Def_Foundations_BLSMarking

/-!
# The BLS chosen-message experiment and independent marking

An adversary on two ports gets a BLS public key. Port zero signs up to Q
messages and port one gives public hash answers. The two handlers and the
final verification share the same sampled function from a finite message
space to G1. Each public hash returns a point encoding. The transcript
records the fresh verified message and the distinct messages signed.
The loss lemma concerns the experiment followed by independent marking.
The conversion of this experiment into an oracle-free co-CDH machine is
a separate reduction obligation.
-/
namespace Foundations.BLSForgery
open SigabaNeo Cslib Pairing BLSGroupROM ROM

variable {I : Type} [Fintype I] [DecidableEq I]
variable (P : Certified.Params) (code : I ↪ Word)

/-- Unrecognized messages and excess signing requests are rejected. -/
noncomputable def handler (Q : ℕ) (a : Scalar P) (H : I → Scalar P)
    (query : Fin 2 × Word) (signed : List I) : PMF (Word × List I) :=
  match decodeBy code query.2 with
  | none => PMF.pure ([],signed)
  | some m =>
    if query.1 = 1 then PMF.pure (P.val.g1 (H m).val,signed)
    else if signed.length < Q then PMF.pure (P.val.g1 (a.val*(H m).val%P.val.q),m::signed)
    else PMF.pure ([],signed)

open Classical in
noncomputable def finish (a : Scalar P) (H : I → Scalar P) (w : Word) (signed : List I) :
    BLSMarking.Transcript I :=
  match decodeArgs 2 w with
  | some [m,sig] =>
    match decodeBy code m with
    | some j => if BLSArithmetic.Accepts P a (H j) sig then some (j,signed.toFinset) else none
    | none => none
  | _ => none

noncomputable def experiment (Q : ℕ) (A : Machine 2) : PMF (BLSMarking.Transcript I) := do
  let a ← uniformScalar P
  let H ← Probability.PMF.pi (fun _ : I => uniformScalar P)
  let (w,signed) ← A.runWith (handler P code Q a H) (P.val.g2 a.val) []
  return finish P code a H w signed

theorem marked_forgery (Q : ℕ) (A : Machine 2) :
    prob (experiment P code Q A) (BLSMarking.eligible Q) ≤ 2.72*((Q:ℝ)+1) *
      prob ((experiment P code Q A).bind (BLSMarking.post Q)) (· = true) :=
  BLSMarking.transcript_loss _ _

end Foundations.BLSForgery
