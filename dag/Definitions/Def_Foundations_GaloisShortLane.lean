import Definitions.Def_Foundations_GaloisHashedPrivacy

/-! The high 96 bits of a short-IV counter are precisely the transmitted IV.
This separates distinct fixed-length IVs during an adaptive mixed schedule. -/
namespace Foundations.GaloisShortLane
open SigabaNeo Cslib Probability.PMF GaloisPolynomial GaloisConcreteField GaloisBlockQueries GaloisSerializedDigest
open GaloisVariableTranscript GaloisLaneSecurity
open GaloisPRFObserver (observed)
open GaloisHashedIV GaloisLaneCoupling GaloisIVDomains GaloisLaneRisk

theorem upper (a : GaloisCounter.Addr) : hi (wire a)=bigEndian 96 a.1 := by
  funext i
  have x : hi (wire a) i=wire a ⟨i.val,by omega⟩ := rfl
  rw [x,← (bigEndian 128).apply_symm_apply (wire a),bigEndian_bit,wire_val,bigEndian_bit,
    Nat.mul_comm a.1.val, Nat.testBit_two_pow_mul_add _ a.2.isLt]
  have jj : i.val<96 := i.isLt
  simp [show ¬128-1-i.val<32 by omega,show 128-1-i.val-32=96-1-i.val by omega]

theorem raw (v : NonceBytes) (hv : v.val.length=12) (h : R) : locus h v=PRF.wordFun 96 (bytes v.val) := by
  simp [locus,initial,hv,upper,GaloisCounter.mask,short]

theorem faithful : Function.Injective bytes := by
  intro xs
  induction xs with
  | nil =>
    intro ys eq
    cases ys with
    | nil => rfl
    | cons a as =>
      have n := congrArg List.length eq
      simp only [bytes_len,List.length_nil,List.length_cons] at n
      omega
  | cons a xs ih =>
    intro ys eq
    cases ys with
    | nil =>
      have n := congrArg List.length eq
      simp only [bytes_len,List.length_nil,List.length_cons] at n
      omega
    | cons b ys =>
      change byteWord a ++ bytes xs = byteWord b ++ bytes ys at eq
      have len (z : GaloisLengths.Byte) : (byteWord z).length=8 := by simp [byteWord]
      have left := congrArg (List.take 8) eq
      have split (z : GaloisLengths.Byte) (w : List Bool) : (byteWord z ++ w).take 8=byteWord z := by
        rw [← len z,List.take_left]
      simp only [split] at left
      have ex : a=b := (bigEndian 8).injective (List.ofFn_injective left)
      subst b
      exact congrArg (a::·) (ih (List.append_cancel_left eq))

theorem distinct (h : R) (v w : NonceBytes) (hv : v.val.length=12) (hw : w.val.length=12) (ne : v≠w) :
    locus h v≠locus h w := by
  intro e
  rw [raw v hv,raw w hw] at e
  have a := congrArg PRF.funWord e
  have size (x : NonceBytes) (hx : x.val.length=12) : (bytes x.val).length=96 := by simp [bytes_len,hx]
  have back (x : NonceBytes) (hx : x.val.length=12) : PRF.funWord (PRF.wordFun 96 (bytes x.val))=bytes x.val := by
    rw [← size x hx,PRF.funWord_wordFun]
  rw [back v hv,back w hw] at a
  exact ne (Subtype.ext (faithful a))

def ValidMixed (B : ℕ) (v : NonceBytes) := v.val≠[] ∧ ivBlocks v≤B ∧
  (v.val.length=12 → PRF.wordFun 96 (bytes v.val)≠hi zeroBits)

theorem pair (B : ℕ) (x y : NonceBytes) (hx : ValidMixed B x) (hy : ValidMixed B y) (ne : x≠y) :
    prob (uniformOfFintype R) (fun h => locus h x=locus h y) ≤ rate B := by
  by_cases xx : x.val.length=12
  · by_cases yy : y.val.length=12
    · simp [distinct _ x y xx yy ne,prob,rate] <;> positivity
    · have H := hit_pair B y x ⟨hy.1,yy,hy.2.1⟩ hx.2.1 ne.symm
      simpa only [eq_comm] using H
  · exact hit_pair B x y ⟨hx.1,xx,hx.2.1⟩ hy.2.1 ne

theorem reserved (B : ℕ) (v : NonceBytes) (ok : ValidMixed B v) :
    prob (uniformOfFintype R) (fun h => locus h v=hi zeroBits) ≤ rate B := by
  by_cases hv : v.val.length=12
  · simp [raw v hv,ok.2.2 hv,prob,rate] <;> positivity
  · have h := hit_pair B v emptyIV ⟨ok.1,hv,ok.2.1⟩ (by change 0≤B;omega) (fun e => ok.1 (congrArg Subtype.val e))
    simpa only [zero_locus] using h
theorem mixed {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (test : History t → Bool)
    (q B s k : ℕ) (I : Impl BlockCipher.sig)
    (valid : ∀ l∈(full ask (ideal t u hw) q []).support,
      (names l).Nodup ∧ (∀ v∈names l,ValidMixed B v) ∧ l.length≤q) :
    let D := GaloisBlockIntegrity.keyed s k I
    let a := program u hw ask (fun l => pure (test l)) q []
    let N := q*(L+2)
    a.IsQueryBounded N ∧
      |success u hw ask (fun l => pure (test l)) q D-
        prob (full ask (ideal t u hw) q []) (fun z => test z=true)| ≤
      |observed D a-observed GaloisBlockIntegrity.permutations a|+
        (N.choose 2:ℝ)/2^128+((q+1).choose 2:ℝ)*rate B := by
  apply GaloisHashedPrivacy.from_risk
  exact for_policy u hw ask q B (ValidMixed B) (pair B) (reserved B) valid
end Foundations.GaloisShortLane
