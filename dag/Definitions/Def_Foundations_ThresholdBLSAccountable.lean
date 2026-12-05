import Definitions.Def_Foundations_ThresholdBLSSpan

/-! Trusted independent keys, public signer trace and extraction for Theorem 22.6. -/
namespace Foundations.ThresholdBLSAccountable
open SigabaNeo Pairing ThresholdBLSLinear
open BLSAggregateROM (key)
variable (P : Certified.Params) {I : Type} [DecidableEq I]

noncomputable def accepts (pk : I → BLSAggregateROM.Key P) (h : F P) (t : ℕ) (J : Finset I) (s : W) :=
  J.card=t ∧ BLSAggregateROM.aggregateAccepts P true (I:=Unit) (fun _ => scalar P h)
    (J.toList.map fun j => (pk j,())) s

theorem checked (a : I → F P) (h : F P) (t : ℕ) (J : Finset I) (s : W) :
    accepts P (fun j => key P (scalar P (a j))) h t J s ↔ J.card=t ∧ s=sign P (∑ j∈J,a j) h := by
  unfold accepts
  rw [BLSAggregateROM.aggregate_verification_iff]
  have hs (l : List I) : (((l.map fun j => h.val*(a j).val).sum : ℕ) : F P)=h*(l.map a).sum := by
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,ih,ZMod.natCast_zmod_val,mul_add]
  simp only [List.map_map,Function.comp_def,BLSKeyEncoding.honest_contribution,BLSAggregateROM.digest,ThresholdBLSLinear.scalar]
  have eqn := congrArg ZMod.val (hs J.toList)
  simp only [ZMod.val_natCast,Finset.sum_map_toList] at eqn
  simp only [Finset.sum_map_toList,eqn,sign,encode]

noncomputable def aggregate (J : Finset I) (ss : I → W) := target P J.toList (fun _ => 1) ss

theorem honest (a : I → F P) (h : F P) (J : Finset I) :
    aggregate P J (fun j => sign P (a j) h)=sign P (∑ j∈J,a j) h := by
  apply interpolate
  simp

/-- The roster is the cleartext trace carried in the aggregate signature. -/
def trace (z : Finset I × W) := z.1

/-- The victim's unknown key is absent from the list of correction terms. -/
noncomputable def recover (J : Finset I) (v : I) (other : I → F P) (hash forged : W) : W :=
  weighted P [(1,forged),(-∑ j∈J.erase v,other j,hash)]

theorem extract (a other : I → F P) (v : I) (h : F P) (t : ℕ) (J : Finset I) (s : W)
    (accepted : accepts P (fun j => key P (scalar P (a j))) h t J s)
    (framed : v∈trace (J,s)) (known : ∀ j,j≠v → other j=a j) :
    recover P J v other (encode P h) s=sign P (a v) h := by
  obtain ⟨_,rfl⟩ := (checked P a h t J s).1 accepted
  have sub : ∑ j∈J.erase v,other j = ∑ j∈J.erase v,a j :=
    Finset.sum_congr rfl (fun j hj => known _ (Finset.mem_erase.mp hj).1)
  have add := Finset.sum_erase_add _ a (show v∈J from framed)
  have e := weighted_law P [(1,h*(∑ j∈J,a j)),(-∑ j∈J.erase v,other j,h)]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,one_mul] at e
  unfold recover sign
  rw [e,sub,←add]
  congr 1;ring

end Foundations.ThresholdBLSAccountable
