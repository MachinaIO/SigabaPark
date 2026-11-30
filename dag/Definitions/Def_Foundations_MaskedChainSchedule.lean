import Definitions.Def_Foundations_MaskedChainPlant

namespace Foundations.MaskedChainPlant
variable {I M : Type} [DecidableEq I]
def level (j : ℕ) := j.factorization 2
def chunk (tag : ℕ → I) (msg : ℕ → M) (off len : ℕ) : Word I M :=
  (List.range' (off+1) len).map fun j => (tag (level j),msg j)
def target (tag : ℕ → I) (msg : ℕ → M) (off j : ℕ) := (tag (level (off+j)),msg (off+j))

theorem small {d off j : ℕ} (hoff : 2^d ∣ off) (hj : 0 < j) (hlt : j < 2^d) :
    level (off+j) < d := by
  by_contra! h
  have hh := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : off+j ≠ 0)).mpr h
  exact (Nat.not_dvd_of_pos_of_lt hj hlt) ((Nat.dvd_add_iff_right hoff).mpr hh)

theorem middle {d off : ℕ} (hoff : 2^(d+1) ∣ off) : level (off+2^d) = d := by
  have hpos : 0 < 2^d := by positivity
  have hd := (Nat.pow_dvd_pow 2 (Nat.le_succ d)).trans hoff
  have h₁ := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : off+2^d ≠ 0)).mp (dvd_add hd dvd_rfl)
  have h₂ := small hoff hpos (show 2^d < 2^(d+1) by rw [pow_succ]; omega)
  exact Nat.le_antisymm (Nat.le_of_lt_succ h₂) h₁

/-- The highest-level split is found by a descent through the binary interval. -/
def build (tag : ℕ → I) (msg : ℕ → M) : ℕ → ℕ → ℕ → Plan I M
  | 0,off,j => .last [] (tag 0) (msg (off+j))
  | d+1,off,j =>
    let mid := 2^d
    if j < mid then build tag msg d off j else
    let w := chunk tag msg off (mid-1)
    if j = mid then .last w (tag d) (msg (off+mid))
    else .step w (tag d) (msg (off+mid)) (build tag msg d (off+mid) (j-mid))

theorem plan {d off j : ℕ} (tag : ℕ → I) (msg : ℕ → M) (hoff : 2^d ∣ off)
    (hj : 0 < j) (hlt : j < 2^d)
    (hinj : ∀ a < d, ∀ b < d, tag a = tag b → a=b) :
    (build tag msg d off j).valid ∧ (build tag msg d off j).pre = chunk tag msg off (j-1) ∧
    (build tag msg d off j).point = target tag msg off j := by
  induction d generalizing off j with
  | zero => simp at hlt; omega
  | succ d ih =>
    let mid := 2^d
    have hm : 0 < mid := by dsimp [mid]; positivity
    have hlim : j < mid+mid := by simpa [mid,pow_succ,Nat.mul_two] using hlt
    have hd : mid ∣ off := (Nat.pow_dvd_pow 2 (Nat.le_succ d)).trans hoff
    have hf : ∀ a < d, ∀ b < d, tag a = tag b → a=b := fun a ha b hb => hinj a (by omega) b (by omega)
    by_cases left : j < mid
    · simpa only [build,← (show mid = 2^d from rfl),if_pos left] using ih hd hj left hf
    have eqm := middle hoff
    have avoid (s n : ℕ) (div : mid ∣ s) (lt : n < mid) : avoids (tag d) (chunk tag msg s n) := by
      rintro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      obtain ⟨h1,h2⟩ := List.mem_range'_1.mp hi
      have sub := small div (show 0 < i-s by omega) (show i-s < mid by omega)
      rw [Nat.add_sub_of_le (by omega : s ≤ i)] at sub
      intro he
      have := hinj _ (Nat.lt_succ_of_lt sub) _ (Nat.lt_succ_self d) he
      omega
    let w := chunk tag msg off (mid-1)
    have aw : avoids (tag d) w := avoid _ _ hd (by omega)
    by_cases atmid : j=mid
    · subst j
      simp only [build,← (show mid = 2^d from rfl),if_neg left,if_pos rfl]
      exact ⟨aw,rfl,by simp [Plan.point,target,mid,eqm]⟩
    have hp : 0 < j-mid := by omega
    have hl : j-mid < mid := by omega
    have hds : mid ∣ off+mid := dvd_add hd dvd_rfl
    let p := build tag msg d (off+mid) (j-mid)
    obtain ⟨pv,pp,pt⟩ := ih hds hp hl hf
    have final : off+mid+(j-mid) = off+j := by omega
    simp only [build,← (show mid = 2^d from rfl),if_neg left,if_neg atmid]
    refine ⟨⟨aw,?_,?_,pv⟩,?_,?_⟩
    · rw [pp]; exact avoid _ _ hds (by omega)
    · rw [pt]
      change tag (level (off+mid+(j-mid))) ≠ tag d
      have l := small hds hp hl
      exact fun e => (Nat.ne_of_lt l) (hinj _ (by omega) _ (by omega) e)
    · have cut : j-1 = (mid-1)+((j-mid-1)+1) := by omega
      simp only [Plan.pre,pp,w,chunk]
      rw [cut,← List.range'_append_1,List.range'_succ,List.map_append,List.map_cons]
      simp only [show off+1+(mid-1) = off+mid by omega,show level (off+mid) = d from eqm]
    · rw [Plan.point,pt]; simp [target,final]
end Foundations.MaskedChainPlant
