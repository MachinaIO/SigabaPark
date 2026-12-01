import Definitions.Def_Foundations_GaloisReservedFlags

/-! Quantitative mixed-IV domain loss with every 96-bit nonce admitted. -/
set_option maxRecDepth 4096
namespace Foundations.GaloisReservedRisk
open SigabaNeo Cslib Probability.PMF GaloisPolynomial GaloisConcreteField GaloisHashedIV GaloisIVDomains
open GaloisVariableTranscript
open GaloisLaneCoupling (locus hi zeroBits ideal)
open GaloisLaneSecurity (full Flagged good)
open GaloisLaneRisk (names rate hit_pair zero_locus joined_prob)
open GaloisReservedGame (lane)
open GaloisReservedFlags
def Valid (B : ℕ) (v : NonceBytes) := v.val≠[] ∧ ivBlocks v≤B
theorem implies (h : R) (x y : NonceBytes) (eq : lane h x=lane h y) : locus h x=locus h y := by
  unfold lane at eq
  split at eq <;> split at eq <;> simp_all
theorem pair (B : ℕ) (x y : NonceBytes) (hx : Valid B x) (hy : Valid B y) (ne : x≠y) :
    prob (uniformOfFintype R) (fun h => lane h x=lane h y)≤rate B := by
  have dom : prob (uniformOfFintype R) (fun h => lane h x=lane h y) ≤ prob (uniformOfFintype R) (fun h => locus h x=locus h y) :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ((uniformOfFintype R).toOuterMeasure.mono (fun h e => implies h x y e))
  apply dom.trans
  by_cases xx : x.val.length=12
  · by_cases yy : y.val.length=12
    · simp [GaloisShortLane.distinct _ x y xx yy ne,prob,rate] <;> positivity
    · simpa only [eq_comm] using hit_pair B y x ⟨hy.1,yy,hy.2⟩ hx.2 ne.symm
  · exact hit_pair B x y ⟨hx.1,xx,hx.2⟩ hy.2 ne
theorem reserved (B : ℕ) (v : NonceBytes) (hv : Valid B v) :
    prob (uniformOfFintype R) (fun h => lane h v=none)≤rate B := by
  by_cases short : v.val.length=12
  · simp [lane,short,prob,rate] <;> positivity
  · have H := hit_pair B v emptyIV ⟨hv.1,short,hv.2⟩ (by change 0≤B;omega) (fun e => hv.1 (congrArg Subtype.val e))
    have eq (h : R) : lane h v=none ↔ locus h v=hi zeroBits := by simp [lane,short]
    simpa only [eq,zero_locus] using H
theorem hits (B : ℕ) (P : NonceBytes → Prop)
    (pair : ∀ x y, P x → P y → x≠y → prob (uniformOfFintype R) (fun h => lane h x=lane h y)≤rate B)
    (reserved : ∀ x,P x → prob (uniformOfFintype R) (fun h => lane h x=none)≤rate B) (x : NonceBytes) (xs : List NonceBytes) (hx : P x) (ne : x∉xs)
    (sized : ∀ v∈xs,P v) :
    prob (uniformOfFintype R) (fun h => lane h x ∈ xs.map (lane h) ++ [none]) ≤ (xs.length+1:ℕ)*rate B := by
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
    (pair : ∀ x y, P x → P y → x≠y → prob (uniformOfFintype R) (fun h => lane h x=lane h y)≤rate B)
    (reserved : ∀ x,P x → prob (uniformOfFintype R) (fun h => lane h x=none)≤rate B) (xs : List NonceBytes) (distinct : xs.Nodup) (valid : ∀ v∈xs,P v) :
    prob (uniformOfFintype R) (fun h => ¬(xs.map (lane h) ++ [none]).Nodup) ≤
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
    (P : NonceBytes → Prop) (pair : ∀ x y, P x → P y → x≠y → prob (uniformOfFintype R) (fun h => lane h x=lane h y)≤rate B)
    (reserved : ∀ x,P x → prob (uniformOfFintype R) (fun h => lane h x=none)≤rate B)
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
  have eq (h : R) : (names l).map (lane h)=l.map (fun e => lane h e.1) := by simp [names,Function.comp_def]
  simp only [eq] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (by unfold rate; positivity)
  exact_mod_cast Nat.choose_le_choose _ (Nat.succ_le_succ (by simpa [names] using hn))
theorem compare {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q B : ℕ)
    (admit : ∀ l∈(full ask (ideal t u hw) q []).support,
      (names l).Nodup ∧ (∀ v∈names l,Valid B v) ∧ l.length≤q)
    (E : R → History t → Prop) :
    |prob (sampled u hw ask q) (fun z => E z.1 z.2.1)-prob (deferred u hw ask q) (fun z => E z.1 z.2.1)| ≤
      ((q+1).choose 2:ℝ)*rate B := by
  let r := sampled u hw ask q
  let i := deferred u hw ask q
  have h := HashComposeHybrid.difference r i {z | z.2.2=false} {z | E z.1 z.2.1} (by
    rintro ⟨k,l,b⟩ hb
    cases b with
    | false => exact False.elim (hb rfl)
    | true =>
      have eq := congrArg (fun μ : PMF (R × Option (History t)) => μ.toOuterMeasure {(k,some l)}) (filtered u hw ask q)
      change (r.map expose).toOuterMeasure _=(i.map expose).toOuterMeasure _ at eq
      have pre : expose ⁻¹' {(k,some l)} = {(k,l,true)} := by
        ext z
        obtain ⟨y,x,b⟩ := z
        cases b <;> simp [expose,good]
      rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply,pre,PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_apply_singleton] at eq
      exact eq)
  apply h.trans
  have e : i.map Prod.snd = independent u hw ask q := by simp only [i,deferred,independent,PMF.map_bind,PMF.map_comp,Function.comp_def]
  have m := congrArg (fun μ : PMF (Flagged t) => μ.toOuterMeasure {z | z.2=false}) e
  rw [PMF.toOuterMeasure_map_apply] at m
  exact (congrArg ENNReal.toReal m).le.trans (for_policy u hw ask q B (Valid B) (pair B) (reserved B) admit)
end Foundations.GaloisReservedRisk
