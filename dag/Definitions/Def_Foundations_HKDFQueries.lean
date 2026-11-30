import Definitions.Def_Foundations_HKDFOutput
import CslibFrontier.Languages.Probabilistic.QueryCount

/-! # The adaptive HMAC oracle used by HKDF-Expand -/
namespace Foundations.HKDFChain
open Cslib Cslib.OracleComp Cslib.Probability
variable {A Y : Type}
def queryChain {Z : Type} : (n : ℕ) → (Fin n → Option Y → A) → Option Y →
    ((Fin n → Y) → Z) → OracleComp (fun _ : A => Y) Z
  | 0,_,_,done => .pure (done Fin.elim0)
  | n+1,w,x,done => .liftBind (w 0 x) (fun y =>
      queryChain n (fun j => w j.succ) (some y) (fun ys => done (Fin.cons y ys)))

theorem query_cost {Z : Type} (n : ℕ) (w : Fin n → Option Y → A) (x) (done : (Fin n → Y) → Z) :
    IsQueryBounded (queryChain n w x done) n := by
  induction n generalizing x with
  | zero => constructor
  | succ n ih => exact .liftBind _ _ _ fun y => ih _ _ _

def eval {Z : Type} (f : A → Y) : OracleComp (fun _ : A => Y) Z → Z
  | .pure z => z
  | .liftBind a k => eval f (k (f a))

theorem query_law {Z : Type} (n : ℕ) (w : Fin n → Option Y → A) (x)
    (done : (Fin n → Y) → Z) (f : A → Y) :
    eval f (queryChain n w x done) = done (chain n (fun i z => f (w i z)) x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih _ _ _

def expandProgram {q d L : ℕ} (fit : L ≤ q*d) (hq : q ≤ 255) (info : List Octet) :=
  queryChain q (wire (d := d) hq info) none (fun blocks => flatten q d blocks ∘ Fin.castLE fit)

theorem hkdf {q d L : ℕ} (fit : L ≤ q*d) (hq : q ≤ 255) (hd : 0 < d)
    (info salt : List Octet) (hmac : List Octet → List Octet → Block d) (source : PMF (List Octet))
    (D : (Fin L → Octet) → Bool) :
    let mac := fun (k : Block d) => hmac (List.ofFn k)
    let keys := source.map (hmac salt)
    let unif := PMF.uniformOfFintype (Block d)
    let prfTest := D ∘ bytes fit
    let keyTest := fun k => D (eval (mac k) (expandProgram fit hq info))
    IsQueryBounded (expandProgram fit hq info) q ∧
    Function.Injective (fun p : Fin q × Option (Block d) => wire hq info p.1 p.2) ∧
    |test keys keyTest - test (PMF.uniformOfFintype (Fin L → Octet)) D| ≤
      |test keys keyTest - test unif keyTest| +
      |test (unif.map (macRows hq info mac)) prfTest -
        test (PMF.uniformOfFintype (Fin q → Row (Block d))) prfTest| := by
  intro mac keys unif prfTest keyTest
  refine ⟨query_cost _ _ _ _,wire_injective hq hd info,?_⟩
  have he : keyTest = (D ∘ bytes fit) ∘ macRows hq info mac := by
    funext k
    change D (eval (mac k) (queryChain _ _ _ _)) = _
    rw [query_law]
    rfl
  rw [he]
  exact security fit hq info salt mac hmac source D
end Foundations.HKDFChain
