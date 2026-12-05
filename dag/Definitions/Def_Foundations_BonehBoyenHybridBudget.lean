import Definitions.Def_Foundations_BonehBoyenProductBound
import Definitions.Def_Foundations_BonehFranklinNativeGap

/-! Compose both challenge bits at their actual charges. The general product
KDF incurs the square of the field order only on the graph tests. The ROM
index multiplies both stopped gaps and leaves the cipher endpoint unscaled. -/
namespace Foundations.BonehBoyen.HybridBudget
open SigabaNeo Cslib Pairing PuncturedPoints
def signed (n k : ℕ) (D K : Bool → Bool → ℝ) (S : Bool → ℝ) :=
  n*(D false false-D false true)+k*(K false false-K false true)+(S false-S true)-
  k*(K true false-K true true)-n*(D true false-D true true)
def charge (n k : ℕ) (d e : Bool → ℕ) (c : ℕ) := 5*(n^2*(d false+d true)+k^2*(e false+e true)+c)

theorem five (s n k : ℕ) (D K : Bool → Bool → ℝ) (S : Bool → ℝ) (d e : Bool → ℕ) (c : ℕ)
    (hd : ∀ b,IndistBits s (d b) (D b false) (D b true))
    (hk : ∀ b,IndistBits s (e b) (K b false) (K b true)) (hc : IndistBits s c (S false) (S true)) :
    (2:ℝ)^s*(signed n k D K S)^2≤(charge n k d e c:ℝ) := by
  let x := (n:ℝ)*(D false false-D false true)
  let y := (k:ℝ)*(K false false-K false true)
  let z := S false-S true
  let v := -((k:ℝ)*(K true false-K true true))
  let w := -((n:ℝ)*(D true false-D true true))
  have cs : (x+y+z+v+w)^2≤5*(x^2+y^2+z^2+v^2+w^2) := by
    nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (x-v),sq_nonneg (x-w),sq_nonneg (y-z),
      sq_nonneg (y-v),sq_nonneg (y-w),sq_nonneg (z-v),sq_nonneg (z-w),sq_nonneg (v-w)]
  have eq : signed n k D K S=x+y+z+v+w := by simp [signed,x,y,z,v,w,sub_eq_add_neg]
  have d₀ := mul_le_mul_of_nonneg_left (hd false) (sq_nonneg (n:ℝ))
  have d₁ := mul_le_mul_of_nonneg_left (hd true) (sq_nonneg (n:ℝ))
  have k₀ := mul_le_mul_of_nonneg_left (hk false) (sq_nonneg (k:ℝ))
  have k₁ := mul_le_mul_of_nonneg_left (hk true) (sq_nonneg (k:ℝ))
  unfold IndistBits at d₀ d₁ k₀ k₁ hc
  rw [eq];unfold charge;push_cast
  apply (mul_le_mul_of_nonneg_left cs (by positivity : 0≤(2:ℝ)^s)).trans
  dsimp [x,y,z,v,w]
  linarith only [d₀,d₁,k₀,k₁,hc]

theorem product (P : CP) (H G k : ℕ) (κ : F P) (E : Evaluator P.val) (I : Impl KDF.sig)
    (wd : KDF.WellDefined (SelectiveKDF.params P H k) I)
    (kdf : KDF.SecureKDF (SelectiveKDF.params P H k) I) (dh : dbdh.HardAt P.val G)
    (bd : 2^H*DBDHWrapper.loss P.val≤2^G) (p : Cipher.Params) (C : Impl Cipher.sig)
    (cipher : Cipher.SemanticallySecure p C) (hs : H=p.secBits) (A B : Bool → Machine) (M : Machine 1) :
    let D := HybridCosts.db P.val A
    let K := fun b f => (B b).acceptProb (KDF.challenge (GraphKDF.params P H k κ) I f)
    (2:ℝ)^H*(signed 1 1 D K (HybridCosts.ss p C M))^2≤
      (charge 1 1 (fun b => (A b).cost) (fun b => P.val.q^2*(ProductBound.stage P H k κ E (B b)).bound) M.cost:ℝ) := by
  apply five
  · exact fun b => DBDHWrapper.bits _ _ _ dh bd (A b)
  · exact fun b => ProductBound.bits P H k κ E I wd kdf (B b)
  · rw [hs];exact cipher M

theorem private_gap (P : CP) (p : IBE.Params) (C : BonehFranklin.Components) (A : Machine 3) (H : ℕ)
    (params : C.kdfParams=BonehFranklin.KDFHybrid.params P H C.cipherParams.keyLen)
    (messages : ∀ m,IBE.IsMsg p m → Cipher.IsMsg C.cipherParams m) :
    outputsOne (BonehFranklin.privacyExp P.val p C false A)-outputsOne (BonehFranklin.privacyExp P.val p C true A)=
      signed (A.time+1) (A.time+1) (BonehFranklin.NativeGap.dh P p C A) (BonehFranklin.NativeGap.key P p C A H)
        (BonehFranklin.NativeGap.cipher P p C A) := by
  rw [BonehFranklin.NativeGap.bit P p C A H false params messages,BonehFranklin.NativeGap.bit P p C A H true params messages,signed]
  ring
end Foundations.BonehBoyen.HybridBudget
