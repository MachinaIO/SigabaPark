import Definitions.Def_Foundations_PairingFunctionalEvaluation
/-! # Quadratic FE decryption correctness, Boneh–Shoup §15.7.1.1
The two-vector construction follows Dufour Sans, Gay and Pointcheval,
“Reading in the Dark”, Figure 2 (ePrint 2018/206). The ciphertext stores four
source group coordinates per index and one global point. The functional key
contains one twist point besides the public coefficients. The decryption law
is for honestly formed ciphertexts and arbitrary invertible basis choices. -/
namespace Foundations.QuadraticPairingFE
open Pairing PairingFunctionalEvaluation
variable (P : Certified.Params)
local instance : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩
structure Basis (K : Type) where
  a : K
  b : K
  c : K
  d : K
def det (w : Basis (F P)) := w.a*w.d-w.b*w.c
def left (w : Basis (F P)) (x m : F P) :=
  ((w.d*x-w.c*m)/det P w,(-w.b*x+w.a*m)/det P w)
def right (w : Basis (F P)) (y n : F P) := (w.a*y+w.b*n,w.c*y+w.d*n)
theorem dual (w : Basis (F P)) (hw : det P w≠0) (x m y n : F P) :
    (left P w x m).1*(right P w y n).1+(left P w x m).2*(right P w y n).2=x*y+m*n := by
  simp only [left,right]
  field_simp [hw]
  unfold det
  ring
structure Cipher (ι : Type) where
  header : BasePoint
  lhs : ι → BasePoint × BasePoint
  rhs : ι → TwistPoint × TwistPoint
def ciphertext {ι : Type} (w : Basis (F P)) (g : F P) (s t x y : ι → F P) : Cipher ι :=
  ⟨source P g,fun i => let a := left P w (x i) (g*s i); (source P a.1,source P a.2),
    fun i => let b := right P w (y i) (-t i); (twist P b.1,twist P b.2)⟩
def form {ι : Type} (rows : List (ι × ι)) (f : ι × ι → F P) (x y : ι → F P) :=
  (rows.map (fun i => x i.1*y i.2*f i)).sum
def functionalKey {ι : Type} (rows : List (ι × ι)) (f : ι × ι → F P) (s t : ι → F P) :=
  twist P (form P rows f s t)
def cell {ι : Type} (c : Cipher ι) (i : ι × ι) :=
  P.val.mul (P.val.pair (c.lhs i.1).1 (c.rhs i.2).1) (P.val.pair (c.lhs i.1).2 (c.rhs i.2).2)
def decrypt {ι : Type} (c : Cipher ι) (rows : List (ι × ι)) (f : ι × ι → F P) (sk : TwistPoint) :=
  weighted P rows (P.val.pair c.header sk) f (cell P c)
theorem correct {ι : Type} (w : Basis (F P)) (hw : det P w≠0) (g : F P) (s t x y : ι → F P)
    (rows : List (ι × ι)) (f : ι × ι → F P) :
    decrypt P (ciphertext P w g s t x y) rows f (functionalKey P rows f s t)=target P (form P rows f x y) := by
  let v (i : ι × ι) := x i.1*y i.2+(g*s i.1)*(-t i.2)
  have row (i : ι × ι) : cell P (ciphertext P w g s t x y) i=target P (v i) := by
    simp only [cell,ciphertext,pair,plus,dual P w hw,v]
  have cancel : g*form P rows f s t+(rows.map (fun i => v i*f i)).sum=form P rows f x y := by
    induction rows with
    | nil => simp [form]
    | cons i l ih =>
      simp only [form,List.map_cons,List.sum_cons] at ih ⊢
      dsimp only [v] at *
      linear_combination ih
  unfold decrypt functionalKey
  rw [show (ciphertext P w g s t x y).header=source P g from rfl,pair,weighted_eval P rows _ f v _ (fun i _ => row i),cancel]
end Foundations.QuadraticPairingFE
