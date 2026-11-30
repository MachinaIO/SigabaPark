import Definitions.Def_Foundations_LinearSigma_VectorDraw
import Definitions.Def_Foundations_TDFExchange_Routing

/-! # Elementary machine interface for a represented system of linear equations
The linear-map evaluator takes a public statement and a witness vector. Target
projection, module arithmetic, scalar arithmetic, canonical encoding, and word
equality are separate deterministic calls. No protocol phase is an input.
-/
namespace Foundations.LinearSigma.Generic
open SigabaNeo Cslib
abbrev Word := List Bool
abbrev Vec (q n : ℕ) := Fin n → ZMod q

inductive Op where
  | unpack | norm | linear | target | scaleX | addX | subX | scaleV | subV
  | subScalar | invScalar | samePair
  deriving DecidableEq

variable {q n : ℕ} [Fact q.Prime] {V Y : Type} [AddCommGroup V] [Module (ZMod q) V] [Nonempty Y]
variable (M : Model q (Vec q n) V Y) (t : ℕ)

noncomputable def read {A : Type} [Nonempty A] (f : A ↪ Word) : Word → A := Function.invFun f
@[simp] theorem read_word {A : Type} [Nonempty A] (f : A ↪ Word) (x : A) : read f (f x) = x :=
  Function.leftInverse_invFun f.injective x

/-- Binary scalar output words must decode with the same convention as a challenge. -/
structure ScalarWords (q : ℕ) where
  word : ZMod q → Word
  decode : ∀ a, challenge q (word a) = a

noncomputable def operation (S : ScalarWords q) (op : Op) (args : List Word) : Word :=
  let a := args.getD 0 []
  let b := args.getD 1 []
  match op with
  | .unpack => M.xword (unpack q t n a)
  | .norm => M.xword (read M.xword a)
  | .linear => M.vword (M.linear (read M.yword a) (read M.xword b))
  | .target => M.vword (M.target (read M.yword a))
  | .scaleX => M.xword (challenge q a • read M.xword b)
  | .addX => M.xword (read M.xword a + read M.xword b)
  | .subX => M.xword (read M.xword a - read M.xword b)
  | .scaleV => M.vword (challenge q a • read M.vword b)
  | .subV => M.vword (read M.vword a - read M.vword b)
  | .subScalar => S.word (challenge q a - challenge q b)
  | .invScalar => S.word ((challenge q a)⁻¹)
  | .samePair => encBit (decide ((a,b) = (args.getD 2 [],args.getD 3 [])))

/-- The resource parameter for every supplied instruction is its actual machine
cost. Word bounds cover the supplied encodings and the public parameters. -/
structure Arithmetic (p : SigmaProtocol.Params) where
  scalar : ScalarWords q
  width : ℕ
  xwidth : ∀ x, (M.xword x).length ≤ width
  ywidth : ∀ y, (M.yword y).length ≤ width
  vwidth : ∀ v, (M.vword v).length ≤ width
  swidth : ∀ a, (scalar.word a).length ≤ width
  component : Op → Machine
  det : ∀ op, (component op).Deterministic
  law : ∀ op args, args.length ≤ 4 → (∀ w ∈ args, w.length ≤
      16*(width+(SigmaProtocol.paramsWord M.rel p).length+p.chalLen+t*n+2)) →
    (component op).run (encodeTuple args) = PMF.pure (operation M t scalar op args)

variable {M t} {p : SigmaProtocol.Params} (K : Arithmetic M t p)
def base := K.width+(SigmaProtocol.paramsWord M.rel p).length+p.chalLen+t*n+1
def room := 16*(base K+1)
def ops : Finset Op := {.unpack,.norm,.linear,.target,.scaleX,.addX,.subX,.scaleV,.subV,.subScalar,.invScalar,.samePair}
def operationsCost := ops.sup (fun op => (K.component op).cost)
theorem le_ops (op : Op) : (K.component op).cost ≤ operationsCost K :=
  Finset.le_sup (f := fun op => (K.component op).cost) (show op ∈ ops by cases op <;> decide)

end Foundations.LinearSigma.Generic
