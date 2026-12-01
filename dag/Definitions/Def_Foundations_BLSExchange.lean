import Definitions.Def_Foundations_BLSAggregateWire
import Definitions.Def_Foundations_BLSAggregateCorrect
/-! # Optimistic BLS exchange, Boneh–Shoup Protocols 15.1 and 15.2
The two escrow words are required to encode elements of the designated G1.
Bob tests (15.36) in the concrete target group. Tracy's decryption is a
scalar multiplication with the second word as accumulator. -/
namespace Foundations.BLSExchange
open SigabaNeo Cslib Pairing BLSGroupROM BLSArithmetic BLSAggregateWire
variable (P : Certified.Params)
abbrev F := ZMod P.val.q
abbrev W := List Bool
def twist (x : F P) := P.val.smul2 x.val P.val.gen2
def test (t h a : F P) (v w : W) : Prop :=
  ∃ i j : F P, v=group P i ∧ w=group P j ∧
    P.val.pair (point P j.val) P.val.gen2 =
      P.val.mul (P.val.pair (point P i.val) (twist P t)) (P.val.pair (point P h.val) (twist P a))
theorem pairPower (x y : F P) : P.val.pair (point P x.val) (twist P y) =
    P.val.pow P.val.gtGen (x.val*y.val) := P.property.2 ⟨_,ZMod.val_lt x⟩ ⟨_,ZMod.val_lt y⟩
theorem leftPower (x : F P) : P.val.pair (point P x.val) P.val.gen2 = P.val.pow P.val.gtGen x.val := by
  let one : Scalar P := ⟨1,(Params.primes_of_check P.property.1).2.one_lt⟩
  simpa only [point,one,gen2_one,Nat.mul_one] using P.property.2 (⟨_,ZMod.val_lt x⟩ : Scalar P) one
theorem check (t h a : F P) (v w : W) : test P t h a v w ↔
    ∃ i : F P,v=group P i ∧ w=group P (i*t+h*a) := by
  simp only [test,leftPower,pairPower,BLSAggregateROM.product_power,Target.powers_eq_iff _ P.property.1]
  constructor
  · rintro ⟨i,j,hv,hw,he⟩
    have eq : j=i*t+h*a := by
      have H := (ZMod.natCast_eq_natCast_iff' _ _ P.val.q).mpr he
      simpa using H
    exact ⟨i,hv,eq ▸ hw⟩
  · rintro ⟨i,hv,hw⟩
    refine ⟨i,i*t+h*a,hv,hw,?_⟩
    apply (ZMod.natCast_eq_natCast_iff' _ _ P.val.q).mp
    simp
def offer (t h a r : F P) := (group P r,group P (r*t+h*a))
theorem honest (t h a r : F P) : test P t h a (offer P t h a r).1 (offer P t h a r).2 :=
  (check P ..).mpr ⟨r,rfl,rfl⟩
noncomputable def decrypt (t : F P) (v w : W) := linearCall P (-t) v w
theorem recover (t h a : F P) (v w : W) (accepted : test P t h a v w) :
    decrypt P t v w=PMF.pure (group P (h*a)) := by
  obtain ⟨i,rfl,rfl⟩ := (check P ..).mp accepted
  rw [decrypt,linearLaw]
  congr 2 <;> ring
/-- Both deliveries carry the addresses authenticated by the contract. -/
def dispatch {Address : Type} (alice bob : Address) (validBob validAlice : Bool) (sa sb : W) :=
  if validBob && validAlice then some ((alice,sb),(bob,sa)) else none
theorem delivered {Address : Type} (alice bob : Address) (validBob validAlice : Bool) (sa sb : W) (d)
    (h : dispatch alice bob validBob validAlice sa sb=some d) :
    validBob=true ∧ validAlice=true ∧ d=((alice,sb),(bob,sa)) := by
  cases validBob <;> cases validAlice <;> simp_all [dispatch]
end Foundations.BLSExchange
