import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Enumerating strong rational approximations
Boneh–Shoup v0.6, Lemma 16.6. Compute convergents incrementally from Euclidean
quotients and filter by an exact integer comparison. Legendre’s theorem gives
completeness. Every two divisions reduce the denominator by at least a factor
of two. Costs count arithmetic operations, including integer division, remainder,
comparison, and absolute value, independently of operand size.
-/

namespace Foundations.FractionSearch
abbrev Pair := ℕ × ℕ
structure Transform where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
def Transform.eval (M : Transform) (v : Pair) : Pair :=
  (M.a*v.1+M.b*v.2,M.c*v.1+M.d*v.2)
def Transform.next (M : Transform) (q : ℕ) : Transform :=
  ⟨M.a*q+M.b,M.a,M.c*q+M.d,M.c⟩
def seed : Transform := ⟨1,0,0,1⟩
def liftPair (q : ℕ) (v : Pair) : Pair := (q*v.1+v.2,v.1)
theorem next_eval (M : Transform) (q : ℕ) (v : Pair) :
    (M.next q).eval v = M.eval (liftPair q v) := by
  cases M; cases v; unfold Transform.next Transform.eval liftPair; congr 1 <;> ring
@[simp] theorem seed_eval (v : Pair) : seed.eval v = v := by cases v; simp [seed,Transform.eval]

/-- Euclidean division yields one coefficient and emits one convergent per iteration. -/
def enumerate (e n : ℕ) (M : Transform) : List Pair :=
  if hn : n=0 then [] else
    M.eval (e/n,1) :: enumerate n (e%n) (M.next (e/n))
termination_by n
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hn)

/-- A semantic recurrence for the output of a transformed traversal. -/
theorem map_enum (e n : ℕ) (M : Transform) :
    enumerate e n M = (enumerate e n seed).map M.eval := by
  induction n using Nat.strong_induction_on generalizing e M with
  | ind n ih =>
    rw [enumerate.eq_1 e n M,enumerate.eq_1 e n seed]
    split
    · rfl
    · rename_i hn
      rw [List.map_cons,seed_eval,ih _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)) n (M.next _),
        ih _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)) n (seed.next _),List.map_map]
      congr 2
      funext v
      simp [Function.comp_apply,next_eval]

def value (v : Pair) : ℚ := v.1 / v.2

private theorem floor_ratio (e n : ℕ) : ⌊(e:ℝ)/n⌋ = ((e/n : ℕ) : ℤ) := by
  rw [Int.floor_div_natCast,Int.floor_natCast,Int.natCast_ediv]

theorem covers (e n : ℕ) (hn : 0<n) (k : ℕ) :
    ∃ v ∈ enumerate e n seed, 0<v.2 ∧ (n≤e → v.2≤v.1) ∧
      value v = ((e:ℝ)/n).convergent k := by
  induction n using Nat.strong_induction_on generalizing e k with
  | ind n ih =>
    rw [enumerate,dif_neg hn.ne',seed_eval,map_enum n (e%n) (seed.next _)]
    have hfloor := floor_ratio e n
    have hf : (⌊(e:ℝ)/n⌋ : ℚ) = ((e/n:ℕ):ℚ) := by rw [hfloor]; exact Int.cast_natCast _
    have hdiv (h : n≤e) : 1≤e/n := (Nat.le_div_iff_mul_le hn).mpr (by simpa)
    have head (heq : ((e:ℝ)/n).convergent k = (e/n:ℕ)) :
        ∃ v ∈ (e/n,1)::(enumerate n (e%n) seed).map (seed.next (e/n)).eval,
          0<v.2 ∧ (n≤e → v.2≤v.1) ∧ value v = ((e:ℝ)/n).convergent k :=
      ⟨_,List.mem_cons_self ..,Nat.zero_lt_one,hdiv,by simp [value,heq]⟩
    cases k with
    | zero => exact head (by rw [Real.convergent_zero,hf])
    | succ k =>
      by_cases hr : e%n=0
      · apply head
        rw [Real.convergent_succ,hf,Int.fract_div_natCast_eq_div_natCast_mod,hr]; simp
      · have hl := Nat.mod_lt e hn
        obtain ⟨v,hv,hden,hlarge,hvalue⟩ := ih (e%n) hl n (Nat.pos_of_ne_zero hr) k
        have hp : 0<v.1 := hden.trans_le (hlarge hl.le)
        refine ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,hv,rfl⟩),?_,?_,?_⟩
        · simp [next_eval,liftPair,hp]
        · intro h
          simp [next_eval,liftPair]
          nlinarith [Nat.mul_le_mul_right v.1 (hdiv h)]
        · simp only [next_eval,seed_eval,liftPair,value]
          rw [Real.convergent_succ,hf,Int.fract_div_natCast_eq_div_natCast_mod,inv_div,← hvalue]
          simp [value]; push_cast; field_simp <;> ring

theorem reduced (e n : ℕ) (v : Pair) (hv : v ∈ enumerate e n seed) :
    0 < v.2 ∧ (n ≤ e → v.2 ≤ v.1) ∧ v.1.Coprime v.2 := by
  induction n using Nat.strong_induction_on generalizing e v with
  | ind n ih =>
    rw [enumerate] at hv
    split at hv
    · contradiction
    · rename_i hn
      have hpos := Nat.pos_of_ne_zero hn
      rw [seed_eval,map_enum n (e%n),List.mem_cons,List.mem_map] at hv
      rcases hv with rfl | ⟨u,hu,rfl⟩
      · exact ⟨Nat.zero_lt_one,fun he => (Nat.le_div_iff_mul_le hpos).mpr (by simpa),Nat.coprime_one_right _⟩
      · have hl := Nat.mod_lt e hpos
        obtain ⟨ha,hb,hc⟩ := ih _ hl n u hu
        simp only [next_eval,seed_eval,liftPair]
        refine ⟨ha.trans_le (hb hl.le),fun he => ?_,?_⟩
        · have ht : 1≤e/n := (Nat.le_div_iff_mul_le hpos).mpr (by simpa)
          nlinarith [Nat.mul_le_mul_right u.1 ht]
        · simpa [Nat.Coprime,Nat.gcd_comm _ u.1,Nat.add_comm] using hc.symm

/-- Cross multiplication tests the strict approximation inequality using integers. -/
def keep (e n : ℕ) (v : Pair) : Bool :=
  decide (2*v.2*(((e*v.2:ℕ):ℤ)-(n*v.1:ℕ)).natAbs < n)

/-- Reduced numerator-denominator pairs are the output, so no gcd work is charged for normalization. -/
def answers (e n : ℕ) := (enumerate e n seed).filter (keep e n)
def Approx (e n : ℕ) (r : ℚ) := |(e:ℝ)/n-r| < 1/(2*(r.den:ℝ)^2)

theorem keep_iff (e n : ℕ) (hn : 0<n) (v : Pair) (hv : v ∈ enumerate e n seed) :
    keep e n v = true ↔ Approx e n (value v) := by
  obtain ⟨hb,_,hc⟩ := reduced e n v hv
  have bd : (value v).den = v.2 := by
    simpa [value] using Rat.den_div_eq_of_coprime (a := (v.1:ℤ)) (b := (v.2:ℤ))
      (by exact_mod_cast hb) (by simpa using hc)
  unfold keep Approx; rw [decide_eq_true_eq,bd]
  have hp : (0:ℝ)<n := by positivity
  have hq : (0:ℝ)<v.2 := by positivity
  rw [show ((value v:ℚ):ℝ) = (v.1:ℝ)/v.2 by simp [value],
    div_sub_div _ _ hp.ne' hq.ne',abs_div,abs_of_pos (mul_pos hp hq),div_lt_div_iff₀ (mul_pos hp hq) (by positivity)]
  have norm : ((((e*v.2:ℕ):ℤ)-(n*v.1:ℕ)).natAbs : ℝ) = |(e:ℝ)*v.2-n*v.1| := by
    rw [Nat.cast_natAbs];push_cast;ring_nf
  constructor
  · intro h
    have h' : (2:ℝ)*v.2*((((e*v.2:ℕ):ℤ)-(n*v.1:ℕ)).natAbs:ℝ)<n := by exact_mod_cast h
    rw [norm] at h'; nlinarith [mul_lt_mul_of_pos_right h' hq]
  · intro h
    suffices h' : (2:ℝ)*v.2*((((e*v.2:ℕ):ℤ)-(n*v.1:ℕ)).natAbs:ℝ)<n by exact_mod_cast h'
    rw [norm]; by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_right bad hq.le]

theorem complete (e n : ℕ) (hn : 0<n) (r : ℚ) :
    r ∈ (answers e n).map value ↔ Approx e n r := by
  constructor
  · rintro h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm,hk⟩ := List.mem_filter.mp hv
    exact (keep_iff e n hn v hm).mp hk
  · intro h
    obtain ⟨k,hk⟩ := Real.exists_rat_eq_convergent h
    obtain ⟨v,hv,_,_,hv'⟩ := covers e n hn k
    have eq := hv'.trans hk.symm
    exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,(keep_iff e n hn v hv).mpr (eq ▸ h)⟩,eq⟩

def rounds (e n : ℕ) := (enumerate e n seed).length
theorem rounds_zero (e : ℕ) : rounds e 0 = 0 := by rw [rounds,enumerate]; rfl
theorem rounds_step (e n : ℕ) (hn : 0<n) : rounds e n = rounds n (e%n)+1 := by
  unfold rounds; rw [enumerate.eq_1 e n seed,dif_neg hn.ne',map_enum,List.length_cons,List.length_map]

theorem two_remainders (n r : ℕ) (hr : 0<r) (hlt : r<n) : 2*(n%r) ≤ n := by
  by_cases h : 2*r ≤ n
  · have := Nat.mod_lt n hr;omega
  · have hd : n/r = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have eq := Nat.mod_add_div n r
    rw [hd,Nat.mul_one] at eq;omega

theorem pow_rounds (e n : ℕ) (hn : 2≤n) : 2^(rounds e n) ≤ n^2 := by
  induction n using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    rw [rounds_step _ _ (by omega)]
    let r := e%n
    have hr : r<n := Nat.mod_lt _ (by omega)
    change 2^(rounds n r+1) ≤ n^2
    by_cases h0 : r=0
    · rw [h0,rounds_zero]; exact (show 2^(0+1) ≤ 2^2 by decide).trans (Nat.pow_le_pow_left hn _)
    · rw [rounds_step _ _ (by omega),pow_succ,pow_succ]
      let t := n%r
      have ht : t<r := Nat.mod_lt _ (by omega)
      have hh := two_remainders n r (by omega) hr
      change 2*t ≤ n at hh
      change 2^(rounds r t)*2*2 ≤ n^2
      by_cases ht0 : t=0
      · rw [ht0,rounds_zero]; nlinarith
      · by_cases ht1 : t=1
        · rw [ht1,rounds_step _ _ (by decide),Nat.mod_one,rounds_zero]; exact (show 2^(0+1)*2*2 ≤ 3^2 by decide).trans (Nat.pow_le_pow_left (by omega) _)
        · have h := ih t (by omega) r (by omega)
          nlinarith [Nat.mul_self_le_mul_self hh]

theorem rounds_bound (e n : ℕ) (hn : 2≤n) : (rounds e n : ℝ) ≤ 2*Real.logb 2 n := by
  have h : (2:ℝ)^rounds e n ≤ (n:ℝ)^2 := by exact_mod_cast pow_rounds e n hn
  have hh := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) h
  simpa [Real.logb_pow] using hh

/-- Each primitive arithmetic operation or comparison charges one unit.
Control, tuple construction and the output list use no arithmetic units. -/
abbrev Counted (α : Type) := α × ℕ
def op {α : Type} (x : α) : Counted α := (x,1)
def seq {α β : Type} (x : Counted α) (f : α → Counted β) : Counted β :=
  let y := f x.1
  (y.1,x.2+y.2)
def round (E D e n : ℕ) (M : Transform) : Counted (Pair × Transform × ℕ × Bool) :=
  seq (op (e/n)) fun q => seq (op (e%n)) fun r =>
  seq (op (M.a*q)) fun aq => seq (op (aq+M.b)) fun a =>
  seq (op (M.c*q)) fun cq => seq (op (cq+M.d)) fun b =>
  seq (op (E*b)) fun u => seq (op (D*a)) fun v =>
  seq (op ((u:ℤ)-v)) fun diff => seq (op diff.natAbs) fun dist =>
  seq (op (2*b)) fun t => seq (op (t*dist)) fun size =>
  seq (op (decide (size<D))) fun accept =>
    (((a,b),⟨a,M.a,b,M.c⟩,r,accept),0)

theorem round_eq (E D e n : ℕ) (M : Transform) :
    round E D e n M = ((M.eval (e/n,1),M.next (e/n),e%n,keep E D (M.eval (e/n,1))),13) := by
  simp [round,seq,op,Transform.eval,Transform.next,keep]

/-- Run and meter the Euclidean traversal, returning only pairs that pass the strict test. -/
def search (E D e n : ℕ) (M : Transform) : Counted (List Pair) :=
  if hn : n=0 then ([],(op (decide (n=0))).2) else
    let z := round E D e n M
    let rest := search E D n z.1.2.2.1 z.1.2.1
    (if z.1.2.2.2 then z.1.1::rest.1 else rest.1, (op (decide (n=0))).2+z.2+rest.2)
termination_by n
decreasing_by simpa [round_eq] using Nat.mod_lt e (Nat.pos_of_ne_zero hn)

theorem search_eq (E D e n : ℕ) (M : Transform) :
    search E D e n M = ((enumerate e n M).filter (keep E D),14*rounds e n+1) := by
  induction n using Nat.strong_induction_on generalizing e M with
  | ind n ih =>
    rw [search,enumerate]
    split
    · subst n; simp [rounds_zero,op]
    · rename_i hn
      simp only [hn, dite_false,round_eq,op,ih _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)),
        rounds_step e n (Nat.pos_of_ne_zero hn),List.filter_cons]
      split <;> simp <;> omega

theorem search_bounds (e n : ℕ) (hn : 2≤n) :
    let out := search e n e n seed
    (∀ r : ℚ, r ∈ out.1.map value ↔ Approx e n r) ∧
    ((out.1.map value).toFinset.card : ℝ) ≤ 2*Real.logb 2 n ∧
    (out.2 : ℝ) ≤ 28*Real.logb 2 n+1 := by
  rw [search_eq]
  refine ⟨complete e n (by omega),?_,?_⟩
  · have hc := List.toFinset_card_le ((answers e n).map value)
    rw [List.length_map] at hc
    have hf : (answers e n).length ≤ rounds e n := List.length_filter_le _ _
    exact (show (((answers e n).map value).toFinset.card : ℝ) ≤ rounds e n by exact_mod_cast hc.trans hf).trans (rounds_bound e n hn)
  · change (↑(14*rounds e n+1):ℝ) ≤ _
    push_cast; linarith [rounds_bound e n hn]
/-- A signed numerator is handled by comparing its sign once, taking the absolute
value once, and negating each reported numerator in the negative branch. -/
def signedSearch (e : ℤ) (n : ℕ) : Counted (List (ℤ × ℕ)) :=
  seq (op (decide (e<0))) fun neg => seq (op e.natAbs) fun a =>
  let z := search a n a n seed
  (z.1.map fun v => (if neg then -(v.1:ℤ) else (v.1:ℤ),v.2),
   z.2 + if neg then z.1.length else 0)
def signedValue (v : ℤ × ℕ) : ℚ := v.1 / v.2

theorem signed_bounds (e : ℤ) (n : ℕ) (hn : 2≤n) :
    let out := signedSearch e n
    (∀ r : ℚ, r ∈ out.1.map signedValue ↔ |(e:ℝ)/n-r| < 1/(2*(r.den:ℝ)^2)) ∧
      ((out.1.map signedValue).toFinset.card : ℝ) ≤ 2*Real.logb 2 n ∧
      (out.2 : ℝ) ≤ 30*Real.logb 2 n+3 := by
  let a := e.natAbs
  let z := search a n a n seed
  have hs := search_bounds a n hn
  change (∀ r, r ∈ z.1.map value ↔ _) ∧ _ ∧ _ at hs
  have hl : z.1.length ≤ rounds a n := by
    dsimp [z]; rw [search_eq]; exact List.length_filter_le _ _
  have hlen : (z.1.length:ℝ) ≤ 2*Real.logb 2 n :=
    (show (z.1.length:ℝ) ≤ rounds a n by exact_mod_cast hl).trans (rounds_bound a n hn)
  have ht : (z.2:ℝ) ≤ 28*Real.logb 2 n+1 := hs.2.2
  by_cases he : e<0
  · have ha : (e:ℝ) = -(a:ℝ) := by dsimp [a]; rw [Nat.cast_natAbs,abs_of_neg (by exact_mod_cast he)];simp
    have hm : (signedSearch e n).1.map signedValue = (z.1.map value).map Neg.neg := by
      simp [signedSearch,op,seq,z,a,he,List.map_map,Function.comp_def,signedValue,value,neg_div]
    constructor
    · intro r; rw [hm,show r ∈ (z.1.map value).map Neg.neg ↔ -r ∈ z.1.map value by simp [neg_eq_iff_eq_neg],hs.1,ha]
      rw [show -(a:ℝ)/n-(r:ℝ) = -((a:ℝ)/n+(r:ℝ)) by ring,abs_neg]; simp [Approx]
    · constructor
      · have h := List.toFinset_card_le ((signedSearch e n).1.map signedValue)
        rw [hm,List.length_map,List.length_map] at h
        exact (show (((signedSearch e n).1.map signedValue).toFinset.card:ℝ) ≤ z.1.length by rw [hm]; exact_mod_cast h).trans hlen
      · change ((1+(1+(z.2+if decide (e<0) then z.1.length else 0)):ℕ):ℝ) ≤ _
        simp only [he,decide_true,ite_true,Nat.cast_add,Nat.cast_one]; linarith
  · have ha : (e:ℝ) = (a:ℝ) := by dsimp [a]; rw [Nat.cast_natAbs,abs_of_nonneg (by exact_mod_cast le_of_not_gt he)]
    have hm : (signedSearch e n).1.map signedValue = z.1.map value := by
      simp [signedSearch,op,seq,z,a,he,List.map_map,Function.comp_def,signedValue,value,neg_div]
    refine ⟨fun r => ?_,?_,?_⟩
    · rw [hm,ha]; exact hs.1 r
    · rw [hm]; exact hs.2.1
    · change ((1+(1+(z.2+if decide (e<0) then z.1.length else 0)):ℕ):ℝ) ≤ _
      simp only [he,decide_false,Bool.false_eq_true,ite_false,add_zero,Nat.cast_add,Nat.cast_one]
      have hp : 0≤Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1≤n by omega))
      linarith

end Foundations.FractionSearch
