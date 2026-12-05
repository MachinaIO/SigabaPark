import Definitions.Def_Foundations_BLSExchange
/-! # Distribution of the optimistic fair-exchange escrow
Fixing the co-CDH exponents a,b, the two independent masks d,k translate to
Tracy's key a+d and Alice's nonce k-b. Both translations are bijective.
The first-group escrow words use only public co-CDH inputs. -/
namespace Foundations.BLSExchangeSimulation
open Pairing BLSExchange BLSAggregateWire Cslib
variable (P : Certified.Params)
abbrev K := ZMod P.val.q
def masks (a b : K P) : (K P × K P) ≃ (K P × K P) where
  toFun u := (a+u.1,u.2-b)
  invFun v := (v.1-a,v.2+b)
  left_inv := by rintro ⟨d,k⟩; simp
  right_inv := by rintro ⟨t,r⟩; simp
theorem distributed (a b : K P) :
    (Probability.PMF.uniformOfFintype (K P × K P)).map (masks P a b) =
      Probability.PMF.uniformOfFintype (K P × K P) :=
  Probability.PMF.uniformOfFintype_map_equiv _
noncomputable def simulate (publicA hash : List Bool) (d k : K P) : PMF (List Bool × List Bool) := do
  let v ← linearCall P (-1) hash (group P k)
  let ka ← linearCall P k publicA (group P (d*k))
  let w ← linearCall P (-d) hash ka
  return (v,w)
theorem identical (a b d k : K P) :
    simulate P (group P a) (group P b) d k = PMF.pure (offer P (a+d) b a (k-b)) := by
  simp only [simulate,linearLaw,bind,pure,PMF.pure_bind,offer,neg_one_mul]
  congr 3 <;> ring
/-- If unchecked escrow contains the wrong scalar, Tracy returns that scalar. -/
theorem unchecked (t h a r z : K P) :
    decrypt P t (group P r) (group P (r*t+z))=PMF.pure (group P z) ∧
    (z≠h*a → ¬test P t h a (group P r) (group P (r*t+z))) := by
  have inj : Function.Injective (group P) := by
    intro x y eq
    have same := (CurveOrder.encoded_eq P.val.curve (BLSArithmetic.valid P) _ _).mp eq
    change x.val % P.val.q = y.val % P.val.q at same
    apply ZMod.val_injective P.val.q
    simpa only [Nat.mod_eq_of_lt (ZMod.val_lt _)] using same
  constructor
  · rw [decrypt,linearLaw]
    congr 2 <;> ring
  · intro ne accepted
    obtain ⟨i,hi,hw⟩ := (check P ..).mp accepted
    have : r=i := inj hi
    subst i
    exact ne (add_left_cancel (inj hw))
end Foundations.BLSExchangeSimulation
