import Definitions.Def_Foundations_BLSExchange
/-! # Evaluating encoded functions in the certified target subgroup
Shared target operations for §15.7. Output decoding searches a declared
finite range. Its running time depends on that range. -/
namespace Foundations.PairingFunctionalEvaluation
open Pairing BLSArithmetic
variable (P : Certified.Params)
abbrev F := ZMod P.val.q
def target (x : F P) := P.val.pow P.val.gtGen x.val
def source (x : F P) := point P x.val
def twist (x : F P) := BLSExchange.twist P x
theorem reduce (n : ℕ) : P.val.pow P.val.gtGen n=target P (n : F P) := by
  apply (Target.powers_eq_iff _ P.property.1 ..).mpr
  simp [ZMod.val_natCast]
theorem pair (x y : F P) : P.val.pair (source P x) (twist P y)=target P (x*y) := by
  rw [source,twist,BLSExchange.pairPower,reduce]
  simp
theorem plus (x y : F P) : P.val.mul (target P x) (target P y)=target P (x+y) := by
  rw [target,target,BLSAggregateROM.product_power,reduce]
  simp
theorem scale (x k : F P) : P.val.pow (target P x) k.val=target P (x*k) := by
  have hp := (Params.primes_of_check P.property.1).1.pos
  have h : P.val.pow (target P x) k.val=P.val.pow P.val.gtGen (x.val*k.val) := by
    apply Target.image_injective P.val (Target.reduced_pow _ hp ..) (Target.reduced_pow _ hp ..)
    simp only [target,Target.image_pow _ hp,pow_mul]
  rw [h,reduce]
  simp
theorem injective : Function.Injective (target P) := by
  intro a b h
  have eq := (Target.powers_eq_iff _ P.property.1 ..).mp h
  apply ZMod.val_injective P.val.q
  simpa only [Nat.mod_eq_of_lt (ZMod.val_lt _)] using eq
def decode (values : List (F P)) (z : Ext) := values.find? fun x => target P x == z
theorem decoded (values : List (F P)) (x : F P) (hx : x ∈ values) :
    decode P values (target P x)=some x := by
  induction values with
  | nil => simp at hx
  | cons a l ih =>
    by_cases h : a=x
    · simp [decode,h]
    · have ne := (injective P).ne h
      have mem : x∈l := (List.mem_cons.mp hx).resolve_left (Ne.symm h)
      simpa [decode,ne] using ih mem
def weighted {ι : Type} (rows : List ι) (base : Ext) (key : ι → F P) (cells : ι → Ext) :=
  rows.foldl (fun z i => P.val.mul z (P.val.pow (cells i) (key i).val)) base
theorem weighted_eval {ι : Type} (rows : List ι) (base : F P) (key v : ι → F P) (cells : ι → Ext)
    (law : ∀ i∈rows,cells i=target P (v i)) :
    weighted P rows (target P base) key cells=target P (base+(rows.map (fun i => v i*key i)).sum) := by
  induction rows generalizing base with
  | nil => simp [weighted]
  | cons i l ih =>
    unfold weighted
    simp only [List.foldl_cons,law i List.mem_cons_self,scale,plus]
    rw [←weighted,ih _ (fun i hi => law i (List.mem_cons_of_mem _ hi))]
    simp [add_assoc]
end Foundations.PairingFunctionalEvaluation
