import Definitions.Def_Foundations_ElGamalBitMachines
import Definitions.Def_Foundations_ConversationQueueCost
import Definitions.Def_Foundations_SigmaShares

/-! # Verification and extraction of the disjunctive encrypted-bit proof

Verification prepares two Chaum–Pedersen equations and checks them with one
copy of the local verifier. Extraction compares the left shares, then passes
the selected difference quotient to the scalar arithmetic component. -/
namespace Foundations.ElGamalBitChecks
open SigabaNeo Cslib ElGamalStatementSigma ElGamalBitCoins ElGamalBitMachines
open LinearSigma.Generic RevocationTree.Batch
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
abbrev Triple (G : Type) := ElGamalStatementSigma.Cipher G
def check (g : G) (y : Triple G) (u : G × G) (c z : Z q) := decide (lin g y z = u+c • y.2)
def accepts (g : G) (y : Triple G) (u : Msg G) (c : Z q) (z : Answer q) :=
  check g y u.1 z.1 z.2.1 && check g (choices g y).2 u.2 (c-z.1) z.2.2

theorem accepts_iff (g : G) (y : Triple G) (u : Msg G) (c : Z q) (z : Answer q) :
    accepts g y u c z=true ↔ (bitP g (Function.Embedding.refl (Z q))).accept (choices g y) u c z := by
  simp [accepts,check,bitP,SigmaCompose.orP,cp,RepeatedID.liftProtocol,
    Crypto.Protocols.SigmaProtocol.Accepts,Crypto.Protocols.SigmaProtocol.chaumPedersen,
    Crypto.Protocols.SigmaProtocol.linear,lin,choices]
  exact and_congr (decide_eq_true_iff) (decide_eq_true_iff)

def quotient (a b z w : Z q) := (a-b)⁻¹*(z-w)
def branch (c d : Z q) (z w : Answer q) : Bool × Z q × Z q × Z q × Z q :=
  if z.1=w.1 then (false,c-z.1,d-w.1,z.2.2,w.2.2) else (true,z.1,w.1,z.2.1,w.2.1)
def solve (v : Bool × Z q × Z q × Z q × Z q) : Witness q :=
  let x := quotient v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
  if v.1 then .inl x else .inr x

theorem extraction (g : G) (y : Triple G) (u : Msg G) (c d : Z q) (z w : Answer q) :
    solve (branch c d z w) =
    (bitP g (Function.Embedding.refl (Z q))).extract (choices g y) u c z d w := by
  by_cases h : z.1=w.1 <;>
    simp [branch,solve,bitP,SigmaCompose.orP,cp,RepeatedID.liftProtocol,quotient,
      Crypto.Protocols.SigmaProtocol.linearExtract,h]

structure Ops (g : G) where
  cap : ℕ
  statement : Triple G → Msg G → Z q → Answer q → Word
  job : Triple G → G × G → Z q → Z q → Word
  forkInput : Z q → Z q → Answer q → Answer q → Word
  scalars : (Bool × Z q × Z q × Z q × Z q) → Word
  witness : Witness q → Word
  project : Machine
  verify : Machine
  pick : Machine
  divide : Machine
  fits : verify.time ≤ cap
  width : ∀ y u c z,(job y u c z).length ≤ cap
  project_law : ∀ y u c z,project.run (statement y u c z) = PMF.pure (encodeTuple
    [job y u.1 z.1 z.2.1,job (choices g y).2 u.2 (c-z.1) z.2.2])
  check_law : ∀ y u c z,verify.run (job y u c z) = PMF.pure (SigmaShares.result (check g y u c z))
  pick_law : ∀ c d z w,pick.run (forkInput c d z w) = PMF.pure (scalars (branch c d z w))
  divide_law : ∀ v,divide.run (scalars v)=PMF.pure (witness (solve v))

variable {g : G} (E : Ops (q:=q) g)
noncomputable def verifier := E.project.andThenLin (RevocationTree.Batch.machine E.verify SigmaShares.verdict.M E.cap 2 0)
noncomputable def extractor := E.pick.andThenLin E.divide

theorem verify_run (y : Triple G) (u : Msg G) (c : Z q) (z : Answer q) :
    (verifier E).run (E.statement y u c z) = PMF.pure (SigmaShares.result (accepts g y u c z)) := by
  let xs := [E.job y u.1 z.1 z.2.1,E.job (choices g y).2 u.2 (c-z.1) z.2.2]
  have h := run_machine E.verify SigmaShares.verdict.M E.cap xs [] E.fits
    (by simp [xs,E.width])
  rw [verifier,Machine.run_andThenLin,E.project_law,PMF.pure_bind]
  simpa [xs,allCalls,E.check_law,accepts,SigmaShares.verdict_run] using h

theorem extract_run (c d : Z q) (z w : Answer q) :
    (extractor E).run (E.forkInput c d z w) = PMF.pure (E.witness (solve (branch c d z w))) := by
  rw [extractor,Machine.run_andThenLin,E.pick_law,PMF.pure_bind,E.divide_law]

end Foundations.ElGamalBitChecks
