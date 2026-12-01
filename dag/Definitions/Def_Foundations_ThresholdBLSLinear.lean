import Definitions.Def_Foundations_BLSKeyEncoding
import Definitions.Def_Foundations_BLSExtraction
import Definitions.Def_Foundations_ThresholdSpanSharing

/-! Weighted combinations of BLS wire signatures on a certified pairing. -/
namespace Foundations.ThresholdBLSLinear
open SigabaNeo Pairing BLSArithmetic
variable (P : Certified.Params)
abbrev F := ZMod P.val.q
instance prime : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩
abbrev W := List Bool
def scalar (x : F P) : Fin P.val.q := ⟨x.val,ZMod.val_lt x⟩
def encode (x : F P) := P.val.g1 x.val
def sign (x h : F P) := encode P (h*x)
def validShare (x h : F P) (s : W) := Accepts P (scalar P x) (scalar P h) s

theorem valid_iff (x h : F P) (s : W) : validShare P x h s ↔ s=sign P x h := by
  simpa [validShare,sign,encode,scalar,ZMod.val_mul] using BLSAggregateROM.honest_signature P (scalar P x) (scalar P h) s

def weighted (cs : List (F P × W)) := BLSKeyEncoding.combine P
  (cs.map fun (c,w) => P.val.curve.smul c.val (BLSExtraction.readPoint P w))

theorem weighted_law (xs : List (F P × F P)) :
    weighted P (xs.map fun (c,x) => (c,encode P x)) = encode P ((xs.map fun (c,x) => c*x).sum) := by
  let ex := fun v : F P × F P => v.1.val*v.2.val
  have points : (xs.map (fun v => (v.1,encode P v.2))).map
      (fun v => P.val.curve.smul v.1.val (BLSExtraction.readPoint P v.2)) = (xs.map ex).map (point P) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro v _
    rw [Function.comp_apply,Function.comp_apply]
    change P.val.curve.smul v.1.val (BLSExtraction.readPoint P (P.val.curve.encPoint (point P v.2.val))) = _
    rw [BLSExtraction.read_encoded _ _ (point_reduced ..),scalar_point]
  have castSum : (((xs.map ex).sum : ℕ) : F P)=(xs.map fun v => v.1*v.2).sum := by
    clear points
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ex,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul] at ih ⊢;exact ih
  unfold weighted
  rw [points,BLSKeyEncoding.combine_points,encode,←castSum,ZMod.val_natCast]

def target {I : Type} (rows : List I) (c : I → F P) (s : I → W) :=
  weighted P (rows.map fun j => (c j,s j))

theorem interpolate {I : Type} (rows : List I) (c a : I → F P) (x h : F P)
    (rec : (rows.map fun j => c j*a j).sum=x) :
    target P rows c (fun j => sign P (a j) h)=sign P x h := by
  have eqn (v : List I) : (v.map fun j => c j*(h*a j)).sum=h*(v.map fun j => c j*a j).sum := by
    induction v with
    | nil => simp
    | cons j v ih => simp only [List.map_cons,List.sum_cons,ih,mul_add];ring
  unfold target sign
  have e := weighted_law P (rows.map fun j => (c j,h*a j))
  simpa only [List.map_map,Function.comp_def,eqn,rec] using e

end Foundations.ThresholdBLSLinear
