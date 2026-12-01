import Definitions.Def_Foundations_GaloisLaneSecurity

/-! Bound the probability of stopping under adaptive variable-length hashed
IVs. A possible collision with the reserved hash lane is included once per
request, in addition to the unordered pairs of record lanes. -/
set_option maxRecDepth 4096
namespace Foundations.GaloisLaneRisk
open SigabaNeo Cslib Probability.PMF GaloisLengths GaloisPolynomial GaloisConcreteField
open GaloisHashedIV GaloisVariableTranscript GaloisLaneCoupling GaloisLaneSecurity GaloisIVDomains
noncomputable def names {t : ℕ} (l : History t) := l.map Prod.fst
def Valid (B : ℕ) (v : NonceBytes) := v.val≠[] ∧ v.val.length≠12 ∧ ivBlocks v≤B
noncomputable def rate (B : ℕ) : ℝ := ((B+1:ℕ):ℝ)/2^96
theorem joined_prob {α : Type} (D : PMF α) (P Q : α → Prop) :
    prob D (fun x => P x ∨ Q x) ≤ prob D P + prob D Q := by
  apply ENNReal.toReal_le_add _ (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
  exact MeasureTheory.measure_union_le (μ:=D.toOuterMeasure) {x | P x} {x | Q x}

theorem field_locus (h : R) (v : NonceBytes) :
    GaloisPrefixBound.tagPrefix 96 32 rfl (fieldIV h v) = locus h v := by
  simp [GaloisPrefixBound.tagPrefix,fieldIV,locus,hi]

theorem hit_pair (B : ℕ) (x y : NonceBytes) (hx : Valid B x) (hy : ivBlocks y≤B) (ne : x≠y) :
    prob (uniformOfFintype R) (fun h => locus h x=locus h y) ≤ rate B := by
  have H := shared x y hx.2.1 hx.1 ne
  simp only [field_locus] at H
  apply H.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.add_le_add_right (max_le hx.2.2 hy) 1

theorem zero_locus (h : R) : locus h emptyIV=hi zeroBits := by
  simp [locus,initial,show emptyIV.val.length≠12 by decide,empty_hash,zeroBits]
  rfl

theorem hits (B : ℕ) (P : NonceBytes → Prop)
    (pair : ∀ x y, P x → P y → x≠y → prob (uniformOfFintype R) (fun h => locus h x=locus h y)≤rate B)
    (reserved : ∀ x,P x → prob (uniformOfFintype R) (fun h => locus h x=hi zeroBits)≤rate B) (x : NonceBytes) (xs : List NonceBytes) (hx : P x) (ne : x∉xs)
    (sized : ∀ v∈xs,P v) :
    prob (uniformOfFintype R) (fun h => locus h x ∈ xs.map (locus h) ++ [hi zeroBits]) ≤ (xs.length+1:ℕ)*rate B := by
  induction xs with
  | nil =>
    have H := reserved x hx
    simpa [zero_locus] using H
  | cons y ys ih =>
    have a := pair x y hx (sized y (by simp)) (fun e => ne (by simp [e]))
    have b := ih (fun e => ne (by simp [e])) (fun v hv => sized v (by simp [hv]))
    simp only [List.map_cons,List.cons_append,List.mem_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    exact (joined_prob _ _ _).trans (by linarith [a,b])

theorem list_bound (B : ℕ) (P : NonceBytes → Prop)
    (pair : ∀ x y, P x → P y → x≠y → prob (uniformOfFintype R) (fun h => locus h x=locus h y)≤rate B)
    (reserved : ∀ x,P x → prob (uniformOfFintype R) (fun h => locus h x=hi zeroBits)≤rate B) (xs : List NonceBytes) (distinct : xs.Nodup) (valid : ∀ v∈xs,P v) :
    prob (uniformOfFintype R) (fun h => ¬(xs.map (locus h) ++ [hi zeroBits]).Nodup) ≤
      ((xs.length+1).choose 2:ℝ)*rate B := by
  induction xs with
  | nil => simp [prob]
  | cons x xs ih =>
    have a := hits B P pair reserved x xs (valid x (by simp)) (List.nodup_cons.mp distinct).1 (fun v hv => valid v (by simp [hv]))
    have b := ih (List.nodup_cons.mp distinct).2 (fun v hv => valid v (by simp [hv]))
    simp only [List.map_cons,List.cons_append,List.nodup_cons,not_and_or,not_not,List.length_cons]
    have c : (xs.length+1+1).choose 2 = xs.length+1+(xs.length+1).choose 2 := by rw [Nat.choose_succ_succ,Nat.choose_one_right]
    rw [c,Nat.cast_add,add_mul]
    exact (joined_prob _ _ _).trans (add_le_add a b)

theorem for_policy {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q B : ℕ)
    (P : NonceBytes → Prop) (pair : ∀ x y, P x → P y → x≠y → prob (uniformOfFintype R) (fun h => locus h x=locus h y)≤rate B)
    (reserved : ∀ x,P x → prob (uniformOfFintype R) (fun h => locus h x=hi zeroBits)≤rate B)
    (valid : ∀ l∈(full ask (ideal t u hw) q []).support,
      (names l).Nodup ∧ (∀ v∈names l,P v) ∧ l.length≤q) :
    prob (independent u hw ask q) (fun z => z.2=false) ≤ ((q+1).choose 2:ℝ)*rate B := by
  let D := full ask (ideal t u hw) q []
  change prob ((uniformOfFintype R).bind (fun h => (D.map (mark h)))) _ ≤ _
  simp only [← PMF.bind_pure_comp]
  rw [PMF.bind_comm]
  unfold prob
  apply (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (by unfold rate; positivity)).mp
  apply CramerShoup.outer_bind_le_const
  intro l hl
  obtain ⟨hd,hv,hn⟩ := valid l hl
  change ((uniformOfFintype R).bind (PMF.pure ∘ (fun h => mark h l))).toOuterMeasure _ ≤ _
  rw [PMF.bind_pure_comp,PMF.toOuterMeasure_map_apply]
  apply (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (by unfold rate; positivity)).mpr
  have H := list_bound B P pair reserved (names l) hd hv
  change prob (uniformOfFintype R) (fun h => (mark h l).2=false) ≤ _
  have prop (h : R) : ((mark h l).2=false) = (¬(domains h l).Nodup) := by simp [mark]
  simp only [prop,domains]
  have eq (h : R) : (names l).map (locus h)=l.map (fun e => locus h e.1) := by simp [names,Function.comp_def]
  simp only [eq] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (by unfold rate; positivity)
  exact_mod_cast Nat.choose_le_choose _ (Nat.succ_le_succ (by simpa [names] using hn))
theorem bounded {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q B : ℕ)
    (valid : ∀ l∈(full ask (ideal t u hw) q []).support,
      (names l).Nodup ∧ (∀ v∈names l,Valid B v) ∧ l.length≤q) :
    prob (independent u hw ask q) (fun z => z.2=false) ≤ ((q+1).choose 2:ℝ)*rate B := by
  apply for_policy u hw ask q B (Valid B) (fun x y hx hy ne => hit_pair B x y hx hy.2.2 ne) _ valid
  intro x hx
  have H := hit_pair B x emptyIV hx (by change 0≤B;omega) (fun e => hx.1 (congrArg Subtype.val e))
  simpa only [zero_locus] using H
end Foundations.GaloisLaneRisk
