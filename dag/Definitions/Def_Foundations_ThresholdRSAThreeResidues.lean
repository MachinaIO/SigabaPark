import Definitions.Def_Foundations_ThresholdRSAThreeCPA
import Definitions.Def_Foundations_RSATDF_MachineLemmas

/-! Exercise 22.9. On a nonzero nonunit ciphertext the public gcd reveals
a proper factor of the RSA modulus. The combiner can therefore decrypt
locally. At zero it returns zero; on units it combines exponent shares. -/
namespace Foundations.ThresholdRSAThreeResidues
open Foundations.ThresholdRSAThree
variable {n : ℕ} [NeZero n]

def inverseExp (p q e : ℕ) := ((e : ZMod ((p-1)*(q-1)))⁻¹).val

theorem key_law (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (he : e.Coprime ((p-1)*(q-1))) (hn : n=p*q) :
    0 < inverseExp p q e ∧ ∀ x : ZMod n, (x^e)^(inverseExp p q e)=x := by
  let φ := (p-1)*(q-1)
  have hp' := hp.two_le
  have hq' := hq.two_le
  have ht : 1<φ := by
    have h₁ : 1≤p-1 := by omega
    have h₂ : 1≤q-1 := by omega
    have h₃ : 2≤p-1 ∨ 2≤q-1 := by omega
    rcases h₃ with h | h
    · exact Nat.le_trans (by decide : 2 ≤ 2*1) (Nat.mul_le_mul h h₂)
    · exact Nat.le_trans (by decide : 2 ≤ 1*2) (Nat.mul_le_mul h₁ h)
  letI : NeZero φ := ⟨by omega⟩
  have heq : (e * inverseExp p q e)%φ=1 := by
    have h : ((e : ZMod φ)*(e : ZMod φ)⁻¹)=1 := ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr he)
    have hcast : (e * inverseExp p q e : ℕ) % φ = (((e * inverseExp p q e : ℕ) : ZMod φ)).val := (ZMod.val_natCast ..).symm
    rw [hcast,Nat.cast_mul]
    change ((e : ZMod φ)*((e : ZMod φ)⁻¹.val : ZMod φ)).val=1
    rw [ZMod.natCast_zmod_val,h,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt ht]
  refine ⟨Nat.pos_of_ne_zero (fun h => by simp [h] at heq),?_⟩
  intro x
  have hh := RSATDF.MachineLemmas.rsa_inv hp hq hpq heq (x := x.val) (hn ▸ ZMod.val_lt x)
  rw [← Nat.pow_mod,← hn] at hh
  have hc := congrArg (fun m : ℕ => (m : ZMod n)) hh
  simpa using hc

def publicRoot (e : ℕ) (c : ZMod n) :=
  if c=0 then 0 else let t := c.val.gcd n; c ^ inverseExp t (n/t) e

theorem publicRoot_correct (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hn : n=p*q)
    (hd : 0 < inverseExp p q e) (c : ZMod n) (hc : ¬IsUnit c) :
    publicRoot e c = c^(inverseExp p q e) := by
  by_cases hz : c=0
  · simp [publicRoot,hz,zero_pow hd.ne']
  let t := c.val.gcd n
  have ht1 : t ≠ 1 := by
    intro h
    apply hc
    rw [← ZMod.natCast_zmod_val c,ZMod.isUnit_iff_coprime]
    exact h
  have htn : t ≠ n := by
    intro h
    have hl := Nat.gcd_dvd_left c.val n
    change t ∣ c.val at hl
    rw [h] at hl
    have hv : c.val ≠ 0 := fun he => hz (by rw [← ZMod.natCast_zmod_val c,he];simp)
    exact (Nat.not_le_of_lt (ZMod.val_lt c)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hl)
  have ht : t ∣ p*q := hn ▸ Nat.gcd_dvd_right c.val n
  obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp ht
  have hdv : t=p ∨ t=q := by
    rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hb with rfl | rfl <;> simp_all
  unfold publicRoot
  simp only [hz,if_false]
  change c^inverseExp t (n/t) e = _
  rcases hdv with h | h
  · rw [h,show n/p=q by rw [hn,Nat.mul_div_cancel_left _ hp.pos]]
  · rw [h,show n/q=p by rw [hn,Nat.mul_div_cancel _ hq.pos]]
    apply congrArg (c ^ ·)
    unfold inverseExp
    rw [Nat.mul_comm (q-1) (p-1)]

noncomputable def respond (c : ZMod n) (k : ℤ × ℤ) : U n × U n :=
  open scoped Classical in if h : IsUnit c then response h.unit k else (1,1)

noncomputable def recoverShare (e : ℕ) (c : ZMod n) (i j : Fin 3) (u v : U n × U n) : ZMod n :=
  open scoped Classical in if IsUnit c then ↑(combine i j u v) else publicRoot e c

theorem recover_all (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hn : n=p*q)
    (hd : 0 < inverseExp p q e) (c : ZMod n) (u v : ℤ) (i j : Fin 3) (hij : i≠j) :
    let d := inverseExp p q e
    recoverShare e c i j (respond c (keys d u v i)) (respond c (keys d u v j)) = c^d := by
  classical
  dsimp only
  by_cases hc : IsUnit c
  · rw [recoverShare,if_pos hc,respond,dif_pos hc,respond,dif_pos hc,recover _ _ _ _ _ _ hij]
    simp [hc.unit_spec]
  · simpa [recoverShare,hc] using publicRoot_correct p q e hp hq hn hd c hc

noncomputable def simulateAll (i : Fin 3) (k : ℤ × ℤ) (c x : ZMod n) : Shares n :=
  open scoped Classical in if hc : IsUnit c then
    if hx : IsUnit x then simulate i k hc.unit hx.unit else fun _ => (1,1)
  else fun _ => (1,1)

theorem simulate_all (d : ℕ) (u v : ℤ) (c : ZMod n) (i : Fin 3) :
    simulateAll i (keys d u v i) c (c^d) = fun j => respond c (keys d u v j) := by
  classical
  by_cases hc : IsUnit c
  · have he : (hc.pow d).unit = hc.unit^(d : ℤ) := by ext; simp [hc.unit_spec]
    simp only [simulateAll,respond,dif_pos hc,dif_pos (hc.pow d),he]
    exact simulate_real .. 
  · simp [simulateAll,respond,hc]

end Foundations.ThresholdRSAThreeResidues
