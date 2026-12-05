import Definitions.Def_Foundations_PairingFunctionalEvaluation

/-! # Key-policy ABE for monotone Boolean formulae

OR copies the parent secret and AND splits it additively. Each leaf key is
divided by the master exponent of its label. The decryptor only receives
ciphertext components for present attributes. -/
namespace Foundations.AttributePairingFE
open Pairing PairingFunctionalEvaluation
variable {A : Type} (P : Certified.Params)
local instance : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩
inductive Policy (A : Type)
  | attr (label : A)
  | both (left right : Policy A)
  | either (left right : Policy A)
def allows (present : A → Bool) : Policy A → Bool
  | .attr a => present a
  | .both l r => allows present l && allows present r
  | .either l r => allows present l || allows present r
inductive Key (A : Type)
  | attr (label : A) (point : TwistPoint)
  | both (left right : Key A)
  | either (left right : Key A)
def derive (t : A → F P) (coins : List Bool → F P) : Policy A → List Bool → F P → Key A
  | .attr a, _, y => .attr a (twist P (y/t a))
  | .both l r, path, y => .both (derive t coins l (false::path) (coins path))
      (derive t coins r (true::path) (y-coins path))
  | .either l r, path, y => .either (derive t coins l (false::path) y)
      (derive t coins r (true::path) y)
def components (t : A → F P) (present : A → Bool) (s : F P) (a : A) :=
  if present a then some (source P (s*t a)) else none
def recover (ct : A → Option BasePoint) : Key A → Option Ext
  | .attr a k => (ct a).map (fun x => P.val.pair x k)
  | .both l r => do return P.val.mul (← recover ct l) (← recover ct r)
  | .either l r => (recover ct l).orElse (fun _ => recover ct r)
theorem policy_law (t : A → F P) (ht : ∀ a,t a ≠ 0) (coins : List Bool → F P)
    (present : A → Bool) (s : F P) (p : Policy A) (path : List Bool) (y : F P) :
    recover P (components P t present s) (derive P t coins p path y) =
      if allows present p then some (target P (s*y)) else none := by
  induction p generalizing path y with
  | attr a =>
    cases h : present a <;> simp [recover,components,derive,allows,h,pair,div_eq_mul_inv,show ∀ a, s * t a * (y * (t a)⁻¹) = s*y from fun a => by field_simp [ht a]]
  | both l r il ir =>
    cases hl : allows present l <;> cases hr : allows present r <;>
      simp [recover,derive,allows,il,ir,hl,hr,plus,mul_sub]
  | either l r il ir =>
    cases hl : allows present l <;> cases hr : allows present r <;>
      simp [recover,derive,allows,il,ir,hl,hr,Option.orElse]
end Foundations.AttributePairingFE
