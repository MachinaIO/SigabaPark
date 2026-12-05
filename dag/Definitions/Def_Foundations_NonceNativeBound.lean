import Definitions.Def_Foundations_NonceFilteredForger

/-! # Native strong nonce-MAC security for Carter–Wegman (Theorem 7.10)
The underlying hash and pad keys are independent fixed-length binary strings.
A machine may submit malformed requests or repeat nonces. Only valid fresh
signing calls reach the typed forger. -/
namespace Foundations.NonceNativeBound
open SigabaNeo Cslib NonceWordFilter NonceWordGame NonceFilteredForger
open Cslib.Crypto.Protocols.CarterWegman
open scoped ENNReal

def params (p : UHF.DUFParams) (bits padBits n : ℕ) : NonceMAC.Params :=
  ⟨bits,p.keyLen+padBits,p.msgLens,n⟩

noncomputable def table (p : UHF.DUFParams) (I : Impl UHF.sig) (bits padBits n : ℕ)
    (pad : W → N (params p bits padBits n) → ZMod p.modulus) (k : W) (q : Args (params p bits padBits n)) :=
  sign (NonceHashHybrid.hash p I) (k.take p.keyLen) (pad (k.drop p.keyLen) q.2) q.1

noncomputable instance (m : NonceMAC.Params) : Fintype (N m) := by
  let eqv : (Fin m.nonceLen → Bool) ≃ N m :=
    { toFun := fun x => ⟨PRF.funWord x,PRF.funWord_length x⟩
      invFun := fun x => PRF.wordFun m.nonceLen x.val
      left_inv := PRF.wordFun_funWord
      right_inv := fun x => Subtype.ext (by
        have hw : x.val.length=m.nonceLen := x.property
        change PRF.funWord (PRF.wordFun m.nonceLen x.val)=x.val
        rw [←hw,PRF.funWord_wordFun]) }
  exact Fintype.ofEquiv _ eqv

theorem security (p : UHF.DUFParams) [NeZero p.modulus] (I : Impl UHF.sig) (duf : UHF.EpsDUF p I)
    (hn : 0 ≤ p.eps) (bits padBits n : ℕ) (J : Impl NonceMAC.sig)
    (enc : ZMod p.modulus → W) (read : W → Option (ZMod p.modulus)) (inverse : ∀ y,read (enc y)=some y)
    (pad : W → N (params p bits padBits n) → ZMod p.modulus)
    (fallback : NonceFilteredTrace.Item (params p bits padBits n) (ZMod p.modulus))
    (hs : ∀ k, k.length=p.keyLen+padBits → ∀ q : Args (params p bits padBits n),
      NonceMAC.sign (params p bits padBits n) J k q.1.val q.2.val = PMF.pure (enc (table p I bits padBits n pad k q)))
    (hv : ∀ k, k.length=p.keyLen+padBits → ∀ (q : Args (params p bits padBits n)) t,
      NonceMAC.accepts (params p bits padBits n) J k q.1.val t q.2.val =
        PMF.pure (decide (t=enc (table p I bits padBits n pad k q)))) (A : Machine 1) :
    let m := params p bits padBits n
    let a := A.machine.runOracle A.time (NonceMAC.paramsWord m)
    let B := forger enc read fallback a
    let D := nonceFnDistinguisher (uniformWord p.keyLen) (NonceHashHybrid.hash p I) B
    let F := (uniformWord padBits).map pad
    let U := Probability.PMF.uniformOfFintype (N m → ZMod p.modulus)
    prob (NonceMAC.forgeExp m J A) (·=true) ≤
      |prob (F.bind D) (·=true) - prob (U.bind D) (·=true)| + max (p.eps : ℝ) (1/(p.modulus:ℝ)) := by
  let m := params p bits padBits n
  let a := A.machine.runOracle A.time (NonceMAC.paramsWord m)
  let B := forger enc read fallback a
  let H := NonceHashHybrid.hash p I
  let F := (uniformWord padBits).map pad
  have typed := NonceHashHybrid.bound p I duf hn F B
  apply le_trans _ typed
  rw [CarterWegman.prob_true,CarterWegman.prob_true]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [(NonceWordGame.law m J enc (table p I bits padBits n pad) hs hv A).2]
  change (((uniformWord (p.keyLen+padBits)).bind _ ) true) ≤ _
  rw [show uniformWord (p.keyLen+padBits) = _ from BitString.uniformList_add p.keyLen padBits,PMF.bind_bind]
  unfold maskedNonceStrongGame
  simp only [F,PMF.bind_map,Function.comp_def,Probability.PMF.monad_bind_eq_bind]
  rw [PMF.bind_apply,PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro key
  by_cases hk : key ∈ (uniformWord p.keyLen).support
  · apply mul_le_mul_of_nonneg_left _ zero_le
    rw [PMF.bind_apply,PMF.bind_apply]
    apply ENNReal.tsum_le_tsum
    intro j
    apply mul_le_mul_of_nonneg_left _ zero_le
    have len := BitString.length_of_mem_support_uniformList hk
    have h := one H key (pad j) enc read inverse fallback a
    have keyEq : table p I bits padBits n pad (key++j) =
        fun q => sign H key (pad j q.2) q.1 := by
      funext q
      simp only [table,List.take_left' len,List.drop_left' len,H]
    rw [keyEq]
    exact h
  · simp [(PMF.apply_eq_zero_iff ..).mpr hk]

end Foundations.NonceNativeBound
