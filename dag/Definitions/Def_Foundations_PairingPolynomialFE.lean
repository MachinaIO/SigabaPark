import Definitions.Def_Foundations_QuadraticPairingCipher
/-! # Constants, linear terms and quadratic terms with one ciphertext
Augmenting the attribute vector by a unit coordinate realizes an
inhomogeneous polynomial. Each authorized key fixes all its coefficients. -/
namespace Foundations.PairingPolynomialFE
open Pairing PairingFunctionalEvaluation QuadraticPairingFE QuadraticPairingCipher
variable (P : Certified.Params) {I : Type}
structure Polynomial (I K : Type) where
  constant : K
  linear : I → K
  quadratic : I × I → K
  indices : List I
  pairs : List (I × I)
def rows (f : Polynomial I (F P)) : List (Option I × Option I) :=
  (none,none)::(f.indices.map (fun i => (none,some i))) ++ f.pairs.map (fun (i,j) => (some i,some j))
def coeff (f : Polynomial I (F P)) : Option I × Option I → F P
  | (none,none) => f.constant
  | (none,some i) => f.linear i
  | (some _,none) => 0
  | (some i,some j) => f.quadratic (i,j)
def evaluate (f : Polynomial I (F P)) (x : I → F P) :=
  f.constant+(f.indices.map (fun i => x i*f.linear i)).sum+
    (f.pairs.map (fun (i,j) => x i*x j*f.quadratic (i,j))).sum
theorem represented (f : Polynomial I (F P)) (x : I → F P) :
    form P (rows P f) (coeff P f) (augment P x) (augment P x)=evaluate P f x := by
  simp [form,rows,coeff,augment,evaluate,List.map_map,Function.comp_def,add_assoc]
theorem polynomial (tw : TwistLaw P) (s t : Option I → F P)
    (w : Basis (F P)) (hw : det P w≠0) (g : F P) (x : I → F P)
    (f : Polynomial I (F P)) (values : List (F P)) (mem : evaluate P f x ∈ values) :
    decode P values (QuadraticPairingFE.decrypt P
      (encrypt P (publicKey P s t) w g (augment P x) (augment P x)) (rows P f) (coeff P f)
      (functionalKey P (rows P f) (coeff P f) s t))=some (evaluate P f x) := by
  rw [←represented P f x] at mem ⊢
  exact QuadraticPairingCipher.decoded P tw s t w hw g _ _ _ _ _ mem
end Foundations.PairingPolynomialFE
