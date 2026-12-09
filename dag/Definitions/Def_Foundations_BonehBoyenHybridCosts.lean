import Definitions.Def_Foundations_BonehBoyenTargetKey
import Definitions.Def_Foundations_BonehFranklinKDFHybrid

/-! # Cost composition for the five pairing IBE hybrid transitions
Each world is tested by an actual clocked DBDH, KDF, or native cipher
machine. Both bit branches are charged. The public ROM guessing multiplier
is squared on the DBDH terms. The five-term bound holds before the
independently implemented simulation interfaces are identified.
-/
namespace Foundations.BonehBoyen.HybridCosts
open SigabaNeo Cslib Pairing PuncturedPoints

def delta (n : ℕ) (D K : Bool → Bool → ℝ) (S : Bool → ℝ) :=
  n*(D false false-D false true) + (K false false-K false true) + (S false-S true) -
    (K true false-K true true) - n*(D true false-D true true)

def charge (n : ℕ) (A B : Bool → Machine) (S : Machine 1) :=
  5*(n^2*((A false).cost+(A true).cost)+(B false).cost+(B true).cost+S.cost)

theorem combine (s n : ℕ) (A B : Bool → Machine) (M : Machine 1) (D K : Bool → Bool → ℝ)
    (S : Bool → ℝ) (d : ∀ b, IndistBits s (A b).cost (D b false) (D b true))
    (k : ∀ b, IndistBits s (B b).cost (K b false) (K b true)) (c : IndistBits s M.cost (S false) (S true)) :
    (2:ℝ)^s*(delta n D K S)^2 ≤ (charge n A B M : ℝ) := by
  let x := (n : ℝ)*(D false false-D false true)
  let y := K false false-K false true
  let z := S false-S true
  let v := -(K true false-K true true)
  let w := -((n:ℝ)*(D true false-D true true))
  have csq : (x+y+z+v+w)^2≤5*(x^2+y^2+z^2+v^2+w^2) := by
    nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (x-v),sq_nonneg (x-w),
      sq_nonneg (y-z),sq_nonneg (y-v),sq_nonneg (y-w),sq_nonneg (z-v),sq_nonneg (z-w),sq_nonneg (v-w)]
  have e : delta n D K S=x+y+z+v+w := by simp [delta,x,y,z,v,w,sub_eq_add_neg]
  have h1 := mul_le_mul_of_nonneg_left (d false) (sq_nonneg (n:ℝ))
  have h2 := mul_le_mul_of_nonneg_left (d true) (sq_nonneg (n:ℝ))
  have hk := add_le_add (k false) (k true)
  unfold IndistBits at h1 h2 hk c
  rw [e];unfold charge
  push_cast
  apply (mul_le_mul_of_nonneg_left csq (by positivity : 0≤(2:ℝ)^s)).trans
  dsimp [x,y,z,v,w]
  linarith only [h1,h2,hk,c]

noncomputable def db (g : Group) (A : Bool → Machine) (b f : Bool) :=
  (A b).acceptProb (DBDHWrapper.game g f)
noncomputable def ss (p : Cipher.Params) (I : Impl Cipher.sig) (M : Machine 1) (b : Bool) :=
  outputsOne (Cipher.ssExp p I b M)

theorem selective (P : CP) (H G k s : ℕ) (κ : F P) (I : Impl KDF.sig)
    (wd : KDF.WellDefined (TargetKey.par P H k) I) (ind : TargetKey.independent P H k I)
    (kdf : KDF.SecureKDF (TargetKey.par P H k) I) (dh : dbdh.HardAt P.val G)
    (bd : 2^s*DBDHWrapper.loss P.val≤2^G) (bk : 2^s*TargetKey.overhead P H k≤2^H)
    (p : Cipher.Params) (E : Impl Cipher.sig) (cipher : Cipher.SemanticallySecure p E) (hs : s=p.secBits)
    (A B : Bool → Machine) (M : Machine 1) :
    let K := fun b f => (B b).acceptProb (KDF.challenge (GraphKDF.params P H k κ) I f)
    (2:ℝ)^s*(delta 1 (db P.val A) K (ss p E M))^2≤(charge 1 A B M:ℝ) := by
  apply combine
  · exact fun b => DBDHWrapper.bits _ _ _ dh bd (A b)
  · exact fun b => TargetKey.bits P H k s κ I ind wd kdf bk (B b)
  · rw [hs];exact cipher M

theorem private_ibe (P : CP) (H G k s Q : ℕ) (I : Impl KDF.sig)
    (wd : KDF.WellDefined (BonehFranklin.KDFHybrid.params P H k) I)
    (kdf : KDF.SecureKDF (BonehFranklin.KDFHybrid.params P H k) I)
    (dh : dbdh.HardAt P.val G) (bd : 2^s*DBDHWrapper.loss P.val≤2^G)
    (bk : 2^s*BonehFranklin.KDFHybrid.costFactor P H k≤2^H)
    (p : Cipher.Params) (E : Impl Cipher.sig) (cipher : Cipher.SemanticallySecure p E) (hs : s=p.secBits)
    (A B : Bool → Machine) (M : Machine 1) :
    let K := fun b f => (B b).acceptProb (BonehFranklin.KDFHybrid.headerKey P H k I f)
    (2:ℝ)^s*(delta (Q+1) (db P.val A) K (ss p E M))^2 ≤ (charge (Q+1) A B M:ℝ) := by
  apply combine
  · exact fun b => DBDHWrapper.bits _ _ _ dh bd (A b)
  · intro b
    apply BonehFranklin.KDFHybrid.bits P H k s I _ _ wd kdf bk (B b)
    · exact BLSKeyEncoding.unique P
    · intro x y he
      let f (v : Fin P.val.q) : F P := v.val
      have val (v : Fin P.val.q) : (f v).val=v.val := by simp [f,ZMod.val_natCast,Nat.mod_eq_of_lt v.isLt]
      have hx := KDFGate.target_injective P (a₁:=f x) (a₂:=f y)
      apply Fin.ext
      rw [←val x,←val y]
      exact congrArg ZMod.val (hx (by simpa [SelectiveKDF.Y,val,BonehFranklin.KDFHybrid.Y] using he))
  · rw [hs];exact cipher M

end Foundations.BonehBoyen.HybridCosts
