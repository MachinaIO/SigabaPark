import Definitions.Def_Foundations_Impl_RSAHashWords
import Definitions.Def_Foundations_Impl_RSAHashUnitBridge
import Definitions.Def_Foundations_RSATDF_GenIter

/-! # RSA collision extraction on the full word domain
A non-unit base exposes a proper factor by a gcd. For two units, the textbook
Bézout extractor applies. The same natural-number algorithm handles both cases
using only the public modulus, exponent, challenge, and submitted words. -/

namespace Foundations.RSAHashWords
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashCollision

def factRoot (n e y a : ℕ) : ℕ :=
  let g := n.gcd a
  let phi := (g-1)*(n/g-1)
  y ^ ((e : ZMod phi)⁻¹).val % n

noncomputable def root (n e y a a' b b' : ℕ) : ℕ :=
  if ha : a.Coprime n then
    if ha' : a'.Coprime n then
      if h : y.Coprime n ∧ b<e ∧ b'<e then
        ((fromCollision e (ZMod.unitOfCoprime y h.1)
          (ZMod.unitOfCoprime a ha,⟨b,h.2.1⟩) (ZMod.unitOfCoprime a' ha',⟨b',h.2.2⟩) :
          (ZMod n)ˣ) : ZMod n).val
      else 0
    else factRoot n e y a'
  else factRoot n e y a

private theorem factor_phi {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (ha : 0<a) (hal : a<p*q) (hc : ¬a.Coprime (p*q)) :
    let g := (p*q).gcd a
    (g-1)*((p*q)/g-1)=(p-1)*(q-1) := by
  dsimp only
  by_cases hp' : p ∣ a
  · have hq' : ¬ q ∣ a := fun h =>
      (Nat.not_le_of_lt hal) (Nat.le_of_dvd ha (((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hp' h))
    have hg : (p*q).gcd a = p := by
      rw [Nat.mul_comm, Nat.gcd_mul_of_coprime_of_dvd (hq.coprime_iff_not_dvd.mpr hq') hp']
    simp [hg,hp.pos]
  · have hq' : q ∣ a := by
      by_contra hq'
      exact hc ((hp.coprime_iff_not_dvd.mpr hp').symm.mul_right (hq.coprime_iff_not_dvd.mpr hq').symm)
    rw [Nat.gcd_mul_of_coprime_of_dvd (hp.coprime_iff_not_dvd.mpr hp') hq']
    simp [hq.pos,mul_comm]

private theorem factRoot_ok {p q e x a : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (ha : 0<a) (hal : a<p*q) (hc : ¬a.Coprime (p*q)) (hx : x<p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hφ : 1<(p-1)*(q-1)) :
    factRoot (p*q) e (x^e%(p*q)) a = x := by
  rw [factRoot,factor_phi hp hq hne ha hal hc]
  apply RSATDF.MachineLemmas.rsa_inv hp hq hne _ hx
  let φ := (p-1)*(q-1)
  haveI : NeZero φ := ⟨by dsimp [φ]; omega⟩
  have hz := congrArg ZMod.val (ZMod.coe_mul_inv_eq_one e he)
  change e * ((e:ZMod φ)⁻¹).val % φ = 1
  rw [← ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val]
  exact hz.trans (by simpa only [Nat.cast_one] using (ZMod.val_natCast_of_lt hφ : ((1 : ℕ) : ZMod φ).val = 1))

private theorem coe_hash {n e a y b : ℕ} (ha : a.Coprime n) (hy : y.Coprime n) (hb : b<e) :
    ((hash e (ZMod.unitOfCoprime y hy) (ZMod.unitOfCoprime a ha,⟨b,hb⟩) : (ZMod n)ˣ) : ZMod n) =
      ((a^e*y^b:ℕ):ZMod n) := by simp [RSAHashCollision.hash]

theorem root_ok {p q e x a a' b b' : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    (he : e.Prime) (hc : e.Coprime ((p-1)*(q-1))) (hφ : 1<(p-1)*(q-1))
    (hx : x<p*q) (hxu : x.Coprime (p*q)) (ha : 0<a) (hal : a<p*q)
    (ha' : 0<a') (hal' : a'<p*q) (hb : b<e) (hb' : b'<e) (hd : (a,b)≠(a',b'))
    (hh : a^e*(x^e%(p*q))^b%(p*q) = a'^e*(x^e%(p*q))^b'%(p*q)) :
    root (p*q) e (x^e%(p*q)) a a' b b' = x := by
  let n := p*q
  let y := x^e%n
  haveI : NeZero n := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hy : y.Coprime n := by
    change Nat.gcd (x^e%n) n=1
    rw [← Nat.gcd_rec,Nat.gcd_comm]
    exact hxu.pow_left e
  have card : (Nat.card (ZMod n)ˣ).Coprime e := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne),
      Nat.totient_prime hp,Nat.totient_prime hq]
    exact hc.symm
  change root n e y a a' b b'=x
  unfold root
  split_ifs with hA hA' hY
  · let A := ZMod.unitOfCoprime a hA
    let A' := ZMod.unitOfCoprime a' hA'
    let Y := ZMod.unitOfCoprime y hy
    let X := ZMod.unitOfCoprime x hxu
    have neq : (A,(⟨b,hb⟩ : Fin e)) ≠ (A',⟨b',hb'⟩) := by
      intro h
      apply hd
      apply Prod.ext
      · have h1 := congrArg (fun z : (ZMod n)ˣ × Fin e => (z.1 : ZMod n).val) h
        simpa [A,A',ZMod.val_natCast_of_lt hal,ZMod.val_natCast_of_lt hal'] using h1
      · exact congrArg (fun z : (ZMod n)ˣ × Fin e => z.2.val) h
    have eqh : hash e Y (A,⟨b,hb⟩) = hash e Y (A',⟨b',hb'⟩) := by
      apply Units.ext
      rw [coe_hash,coe_hash,ZMod.natCast_eq_natCast_iff]
      exact hh
    have hpow : X^e=Y := by
      apply Units.ext
      simp [X,Y,y,ZMod.natCast_mod]
    have hr := (powCoprime card).injective ((rsa_extracts he card Y _ _ neq eqh).trans hpow.symm)
    have hv := congrArg (fun u : (ZMod n)ˣ => (u:ZMod n).val) hr
    simpa [X,ZMod.val_natCast_of_lt hx] using hv
  · exact False.elim (hY ⟨hy,hb,hb'⟩)
  · exact factRoot_ok hp hq hne ha' hal' hA' hx hc hφ
  · exact factRoot_ok hp hq hne ha hal hA hx hc hφ

theorem base_pos (l : List Bool) : 0 < base l := by
  simp [base,RSATDF.Gen.val_append',val]

theorem pair_inj {l l' b b' : List Bool} (hl : l.length=l'.length) (hb : b.length=b'.length)
    (hne : l++b≠l'++b') : (base l,val b)≠(base l',val b') := by
  intro h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change base l = base l' at h₁
  change val b = val b' at h₂
  simp [base,RSATDF.Gen.val_append',hl] at h₁
  apply hne
  rw [← toBits_val l,← toBits_val l',← toBits_val b,← toBits_val b',hl,hb,h₁,h₂]

end Foundations.RSAHashWords
