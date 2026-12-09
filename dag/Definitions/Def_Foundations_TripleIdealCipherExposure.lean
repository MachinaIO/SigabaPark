import Definitions.Def_Foundations_TripleIdealCipher
import Definitions.Def_Foundations_PermutationDomains_Comparison
import CslibFrontier.Probability.PMF.Map

namespace Foundations.TripleIdealCipher
open PermutationDomains
variable {K X : Type} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype X] [DecidableEq X]
private abbrev Tab (K X : Type) := Tables (Option K) X
private def part (ks : List K) (p : Tab K X) := cascade (fun i => p (some i)) ks

private theorem part_append (l r : List K) (p : Tab K X) :
    part (l++r) p = (part l p).trans (part r p) := by
  induction l with
  | nil => simp [part,cascade]
  | cons a l ih =>
    change (p (some a)).trans (part (l++r) p) = _
    rw [ih];rfl

private def switch (l r : List K) (j : K) (p : Tab K X) : Tab K X
  | none => ((part l p).trans (p (some j))).trans (part r p)
  | some u => if u=j then (((part l p).symm.trans (p none)).trans (part r p).symm) else p (some u)

private theorem part_switch (l r ks : List K) (j : K) (p : Tab K X) (h : j ∉ ks) :
    part ks (switch l r j p) = part ks p := by
  induction ks with
  | nil => rfl
  | cons a ks ih =>
    simp only [List.mem_cons,not_or] at h
    change ((switch l r j p) (some a)).trans (part ks (switch l r j p)) = _
    rw [ih h.2]
    change (if a=j then _ else p (some a)).trans _ = _
    rw [if_neg (Ne.symm h.1)]
    rfl

private def swap (l r : List K) (j : K) (hl : j∉l) (hr : j∉r) : Tab K X ≃ Tab K X :=
  let inv (p : Tab K X) : switch l r j (switch l r j p) = p := by
    funext u
    cases u with
    | none =>
      change ((part l (switch l r j p)).trans (switch l r j p (some j))).trans (part r (switch l r j p)) = _
      rw [part_switch _ _ _ _ _ hl,part_switch _ _ _ _ _ hr]
      ext x
      simp [switch]
    | some i =>
      by_cases h : i=j
      · subst i
        simp only [switch,ite_true, part_switch _ _ _ _ _ hl,part_switch _ _ _ _ _ hr]
        ext x
        simp
      · simp [switch,h]
  ⟨switch l r j,switch l r j,inv,inv⟩

private theorem pivot (ks : Keys K) (t : List (Entry (Option K) X)) (hg : ¬bad ks t) :
    ∃ (l : List K) (j : K) (r : List K), [ks.1,ks.2.1,ks.2.2] = l++j::r ∧
      j ∉ l ∧ j ∉ r ∧ ¬ touches t j := by
  obtain ⟨a,b,c⟩ := ks
  simp only [bad,not_or,not_not,List.nodup_cons,List.mem_cons,List.mem_singleton,not_or,
    List.nodup_nil,List.not_mem_nil,not_false_eq_true,and_true] at hg
  rcases hg with ⟨⟨⟨hab,hac⟩,hbc⟩,hn⟩
  by_cases ha : touches t a
  · by_cases hb : touches t b
    · exact ⟨[a,b],c,[],rfl,by simp [Ne.symm hac,Ne.symm hbc],by simp,fun hc => hn ⟨ha,hb,hc⟩⟩
    · exact ⟨[a],b,[c],rfl,by simp [Ne.symm hab],by simp [hbc],hb⟩
  · exact ⟨[],a,[b,c],rfl,by simp,by simp [hab,hac],ha⟩

private theorem fixed (ks : Keys K) (ask : Ask (Option K) X) (q : ℕ)
    (test : List (Entry (Option K) X) → Prop) :
    |experiment id ask q test - real ks ask q test| ≤ experiment id ask q (bad ks) := by
  classical
  let sLog := fun p : Tab K X => log ask p q
  let rTab := fun p : Tab K X => table ks (fun i => p (some i))
  let rLog := fun p => log ask (rTab p) q
  let law := Cslib.Probability.PMF.uniformOfFintype (Tab K X)
  have hh (t) (hg : ¬bad ks t) : (law.map sLog) t ≤ (law.map rLog) t := by
    by_cases hex : ∃ p, sLog p = t
    · obtain ⟨s,rfl⟩ := hex
      obtain ⟨l,j,r,hks,hl,hr,hn⟩ := pivot ks _ hg
      let e := swap (X := X) l r j hl hr
      have agr (p : Tab K X) (u a b) (hm : (u,a,b)∈sLog s) :
          rTab (e p) u = p u := by
        cases u with
        | none =>
          change part [ks.1,ks.2.1,ks.2.2] (switch l r j p) = _
          rw [hks,part_append,part_switch _ _ _ _ _ hl]
          change (part l p).trans (((switch l r j p) (some j)).trans (part r (switch l r j p))) = _
          rw [part_switch _ _ _ _ _ hr]
          ext x
          simp [switch]
        | some i =>
          have h : i ≠ j := by rintro rfl;exact hn ⟨a,b,hm⟩
          simp [rTab,table,e,swap,switch,h]
      have equal (p : Tab K X) : sLog p = sLog s ↔ rLog (e p) = sLog s := by
        change log ask p q = _ ↔ log ask (rTab (e p)) q = _
        rw [replay ask s p q,replay ask s (rTab (e p)) q]
        exact forall_congr' fun u => forall_congr' fun a => forall_congr' fun b =>
          ⟨fun h hm => (agr p u a b hm ▸ h hm), fun h hm => (agr p u a b hm ▸ h hm)⟩
      have hc := Nat.card_congr (e.subtypeEquiv (p := fun p => sLog p = sLog s) (q := fun p => rLog p = sLog s) equal)
      simp only [law,Cslib.Probability.PMF.uniformOfFintype_map_apply,hc,le_refl]
    · have h0 : (law.map sLog) t = 0 := ((law.map sLog).apply_eq_zero_iff t).mpr (by
        rw [PMF.mem_support_map_iff];rintro ⟨p,_,hp⟩;exact hex ⟨p,hp⟩)
      simp [h0]
  have h := event_bound (law.map sLog) (law.map rLog) {t | bad ks t} hh {t | test t}
  simpa only [experiment,real,law,sLog,rLog,rTab,id,PMF.toOuterMeasure_map_apply,Set.preimage_ofPred_eq] using h

private noncomputable def hit (P : Prop) : ℝ := by classical exact if P then 1 else 0

private theorem keyMass (t : List (Entry (Option K) X)) (q : ℕ) (ht : t.length ≤ q) :
    ∑ ks : Keys K, hit (bad ks t) ≤ (q : ℝ)^3 + 3*(Fintype.card K : ℝ)^2 := by
  classical
  let v (j : K) := hit (touches t j)
  let S := (t.filterMap (fun e => e.1)).toFinset
  have hm (j : K) : j ∈ S ↔ touches t j := by
    simp only [S,List.mem_toFinset,List.mem_filterMap,touches]
    constructor
    · rintro ⟨⟨u,a,b⟩,hp,hh⟩
      exact ⟨a,b,hh ▸ hp⟩
    · rintro ⟨a,b,h⟩
      exact ⟨(some j,a,b),h,rfl⟩
  have hvs : ∑ j, v j = (S.card : ℝ) := by simp [v,hit,← hm,Finset.sum_boole]
  have hs : S.card ≤ q := ((t.filterMap (fun e => e.1)).toFinset_card_le).trans ((List.length_filterMap_le ..).trans ht)
  have pw (a b c : K) : hit (bad (a,b,c) t) ≤
      hit (a=b) + hit (a=c) + hit (b=c) + v a*v b*v c := by
    simp only [bad,List.nodup_cons,List.mem_cons,List.mem_singleton,List.nodup_nil,
      List.not_mem_nil,not_false_eq_true,and_true,v,hit]
    split_ifs <;> try norm_num <;> tauto
  calc
    _ ≤ ∑ a : K, ∑ b : K, ∑ c : K, (hit (a=b) + hit (a=c) + hit (b=c) + v a*v b*v c) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => pw a b c
    _ = 3*(Fintype.card K : ℝ)^2 + (∑ i, v i)^3 := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simp [hit,Finset.sum_mul, Finset.mul_sum,pow_succ, mul_assoc, Finset.sum_add_distrib]
      ring_nf
      congr 1
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _
      ring
    _ ≤ _ := by rw [hvs,add_comm]; gcongr

private theorem avgBad (ask : Ask (Option K) X) (q : ℕ) :
    ∑ ks : Keys K, experiment id ask q (bad ks) ≤ (q : ℝ)^3 + 3*(Fintype.card K : ℝ)^2 := by
  classical
  have mass (ks : Keys K) : experiment id ask q (bad ks) =
      (∑ p : Tab K X, hit (bad ks (log ask p q))) / Fintype.card (Tab K X) := by
    rw [experiment,Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    simp [hit,Finset.sum_boole]
  simp_rw [mass]
  rw [← Finset.sum_div,Finset.sum_comm]
  apply (div_le_iff₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Tab K X)))).mpr
  have hlen (p : Tab K X) : (log ask p q).length ≤ q := by
    clear mass
    induction q with
    | zero => rfl
    | succ q ih => cases h : ask (log ask p q) <;> simp [log,h] <;> omega
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Tab K X))) (fun p _ => keyMass _ q (hlen p))
  simpa only [Finset.sum_const,Finset.card_univ, nsmul_eq_mul, mul_comm] using H

private theorem bound (ask : Ask (Option K) X) (q : ℕ) (test : List (Entry (Option K) X) → Prop) :
    |experiment id ask q test - realGame ask q test| ≤
      ((q : ℝ)^3 + 3*(Fintype.card K : ℝ)^2) / (Fintype.card K : ℝ)^3 := by
  classical
  let I := experiment id ask q test
  have pos : (0 : ℝ) < Fintype.card (Keys K) := by exact_mod_cast Fintype.card_pos
  have hI : I = (∑ _ks : Keys K, I) / Fintype.card (Keys K) := by
    simp [div_eq_iff pos.ne',mul_comm]
  change |I - (∑ ks, real ks ask q test) / Fintype.card (Keys K)| ≤ _
  rw [hI,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos pos]
  have hcard : (Fintype.card (Keys K) : ℝ) = (Fintype.card K : ℝ)^3 := by
    simp [Keys,Fintype.card_prod];ring
  rw [← hcard]
  apply div_le_div_of_nonneg_right _ pos.le
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ks _ => fixed ks ask q test).trans (avgBad ask q))
end Foundations.TripleIdealCipher

open Foundations.PermutationDomains Foundations.TripleIdealCipher

theorem Foundations.TripleIdealCipher.exposure {K X C : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype C] (coins : PMF C)
    (ask : C → Ask (Option K) X) (q : ℕ) (test : C → List (Entry (Option K) X) → Prop) :
    |(∑ c, (coins c).toReal * experiment id (ask c) q (test c)) -
     (∑ c, (coins c).toReal * realGame (ask c) q (test c))| ≤
      ((q : ℝ)^3 + 3*(Fintype.card K : ℝ)^2) / (Fintype.card K : ℝ)^3 := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ c, (coins c).toReal * (((q : ℝ)^3 + 3*(Fintype.card K : ℝ)^2) / (Fintype.card K : ℝ)^3) := by
      apply Finset.sum_le_sum
      intro c _
      rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (bound (ask c) q (test c)) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul,Cslib.Probability.PMF.sum_toReal,one_mul]
