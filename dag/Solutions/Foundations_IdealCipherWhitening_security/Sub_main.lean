import Definitions.Def_Foundations_IdealCipherWhitening
import Definitions.Def_Foundations_PermutationDomains_Comparison

namespace Foundations.IdealCipherWhitening
open PermutationDomains
variable {K X : Type} [Fintype K] [DecidableEq K] [Nonempty K] [AddCommGroup X]
  [Fintype X] [DecidableEq X]

private noncomputable def hit (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

private def transEntry (p : X × X) (e : Entry (Option K) X) : Entry (Option K) X :=
  (e.1, wire p.1 e.1 e.2.1, wire p.2 e.1 e.2.2)

private def extEntry (p : X × X) (e : Entry (Option K) X) : Entry (Option K) X :=
  (e.1, (wire p.1 e.1).symm e.2.1, (wire p.2 e.1).symm e.2.2)

private def transAsk (pad : X × X) (ask : Ask (Option K) X) : Ask (Option K) X :=
  fun t => (ask (t.map (extEntry pad))).map fun (u,d,z) =>
    (u,d,(if d then wire pad.2 u else wire pad.1 u) z)

private theorem walk (pad : X × X) (ask : Ask (Option K) X) (p : Tables (Option K) X) (q : ℕ) :
    log (transAsk pad ask) p q = (log ask (visible pad p) q).map (transEntry pad) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have inv : extEntry (K := K) pad ∘ transEntry pad = id := by
      funext e
      simp [extEntry,transEntry,Function.comp_def]
    simp only [log,ih,transAsk,List.map_map,inv,List.map_id_fun,id_eq]
    cases h : ask (log ask (visible pad p) q) with
    | none => rfl
    | some cmd =>
      rcases cmd with ⟨u,d,z⟩
      cases d <;> simp [step,transEntry,visible,Equiv.trans_apply]

private theorem avg_eq {A : Type} [Fintype A] (e : A ≃ A) (h : A → ℝ) :
    avg (fun x => h (e x)) = avg h := by
  unfold avg
  rw [Equiv.sum_comp e]

private def visEquiv (pad : X × X) : Tables (Option K) X ≃ Tables (Option K) X :=
  Equiv.piCongrRight fun u => Equiv.equivCongr (wire pad.1 u).symm (wire pad.2 u).symm

private theorem exp_avg {U V : Type} [Fintype V] [DecidableEq V] (f : U → V) (ask : Ask U X)
    (q : ℕ) (test : List (Entry U X) → Prop) :
    experiment f ask q test = avg fun s : Tables V X => hit (test (log ask (fun u => s (f u)) q)) := by
  classical
  rw [experiment,Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp [avg,hit,Finset.sum_boole]

private theorem fixed (k : K) (pad : X × X) (ask : Ask (Option K) X) (q : ℕ)
    (test : List (Entry (Option K) X) → Prop) :
    |idealGame ask q test - avg (fun p : Tables K X =>
      observe ask q test (visible pad (fun u => p (label k u))))| ≤
    avg (fun p : Tables (Option K) X => hit (Bad (label k) ((log ask p q).map (transEntry pad)))) := by
  classical
  let test' := fun t => test (List.map (extEntry pad) t)
  have h := PermutationDomains.separate (label k) (transAsk pad ask) q test'
  simp only [exp_avg,walk,test',List.map_map] at h
  have inv : extEntry (K := K) pad ∘ transEntry pad = id := by
    funext e
    simp [extEntry,transEntry,Function.comp_def]
  simp only [inv,List.map_id_fun,id_eq] at h
  let e := visEquiv (K := K) pad
  have evis (p : Tables (Option K) X) : visible pad p = e p := by rfl
  change |avg (fun p : Tables (Option K) X => observe ask q test (e p)) -
          avg (fun p : Tables K X => observe ask q test (visible pad (fun u => p (label k u))))| ≤
      avg (fun p : Tables (Option K) X => hit (Bad (label k) ((log ask (e p) q).map (transEntry pad)))) at h
  rw [avg_eq e (fun p => hit (Bad (label k) ((log ask p q).map (transEntry pad))))] at h
  simpa only [avg_eq,idealGame] using h

private abbrev E := Entry (Option K) X
private abbrev std (t : List (E (K := K) (X := X))) := t.filter (fun e => e.1.isNone)
private abbrev pubQ (t : List (E (K := K) (X := X))) := t.filter (fun e => e.1.isSome)

private def coll (k : K) (w : X × X) (a b : E (K := K) (X := X)) : Prop :=
  b.1 = some k ∧ (w.1 = b.2.1 - a.2.1 ∨ w.2 = b.2.2 - a.2.2)

private theorem collision_pair (k : K) (w : X × X) (t : List (E (K := K) (X := X)))
    (h : Bad (label k) (t.map (transEntry w))) :
    ∃ (i : Fin (std t).length) (j : Fin (pubQ t).length),
      coll k w ((std t).get i) ((pubQ t).get j) := by
  obtain ⟨u,v,a,b,c,d,hu,hv,hne,hkey,he⟩ := h
  obtain ⟨⟨u',x,y⟩,hx,hux⟩ := List.mem_map.mp hu
  obtain ⟨⟨v',z,l⟩,hz,hvz⟩ := List.mem_map.mp hv
  obtain ⟨rfl,rfl,rfl⟩ := (by simpa [transEntry] using hux : u' = u ∧ _ ∧ _)
  obtain ⟨rfl,rfl,rfl⟩ := (by simpa [transEntry] using hvz : v' = v ∧ _ ∧ _)
  have make (a b : X × X) (ha : (none,a) ∈ t) (hb : (some k,b) ∈ t)
      (he : a.1 + w.1 = b.1 ∨ a.2 + w.2 = b.2) :
      ∃ (i : Fin (std t).length) (j : Fin (pubQ t).length),
        coll k w ((std t).get i) ((pubQ t).get j) := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (show (none,a) ∈ std t by simp [std,ha])
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp (show (some k,b) ∈ pubQ t by simp [pubQ,hb])
    refine ⟨i,j,?_⟩
    rw [hi,hj]
    exact ⟨rfl,he.imp (fun h => by dsimp at *; exact eq_sub_of_add_eq' h)
      (fun h => by dsimp at *; exact eq_sub_of_add_eq' h)⟩
  cases u' with
  | none =>
    cases v' with
    | none => exact (hne rfl).elim
    | some v =>
      have hv : k = v := hkey
      subst v
      apply make (x,y) (z,l) hx hz
      simpa [wire] using he
  | some u =>
    cases v' with
    | some v =>
      have huv : u = v := hkey
      exact (hne (congrArg some huv)).elim
    | none =>
      have hu : u = k := hkey
      subst u
      apply make (z,l) (x,y) hz hx
      simpa [wire] using he.imp Eq.symm Eq.symm

private noncomputable def wt (pads : PMF (X × X)) (v : K × (X × X)) : ℝ :=
  (pads v.2).toReal / Fintype.card K

private theorem mass_pair (pads : PMF (X × X)) (m : ℕ) (hp : PadBound pads m)
    (a b : E (K := K) (X := X)) :
    ∑ v : K × X × X, wt pads v * hit (coll v.1 v.2 a b) ≤
      2 / ((Fintype.card K : ℝ) * m) := by
  classical
  let l := b.2.1 - a.2.1
  let r := b.2.2 - a.2.2
  have hk : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  cases hb : b.1 with
  | none =>
    simpa [coll,hb,hit] using (show 0 ≤ 2 / ((Fintype.card K : ℝ)*m) by positivity)
  | some j =>
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    rotate_left
    · intro i _ hi
      simp [wt,hit,coll,hb,Ne.symm hi]
    · simp
    have hs (w : X × X) : wt pads (j,w) * hit (coll j w a b) =
        (if w.1 = l ∨ w.2 = r then (pads w).toReal else 0) / Fintype.card K := by
      by_cases h : w.1 = l ∨ w.2 = r <;> simp [wt,hit,coll,hb,h,l,r] at *
    simp_rw [hs]
    rw [← Finset.sum_div]
    have hu : (∑ w : X × X, if w.1 = l ∨ w.2 = r then (pads w).toReal else 0) ≤
        (∑ w : X × X, if w.1 = l then (pads w).toReal else 0) +
        (∑ w : X × X, if w.2 = r then (pads w).toReal else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro w _
      split_ifs <;> simp_all [ENNReal.toReal_nonneg]
    calc
      _ ≤ (1 / (m : ℝ) + 1 / m) / Fintype.card K :=
        div_le_div_of_nonneg_right (hu.trans (add_le_add (hp l).1 (hp r).2)) hk.le
      _ = _ := by ring

private theorem mass_log (pads : PMF (X × X)) (m qs qi : ℕ) (hp : PadBound pads m)
    (t : List (E (K := K) (X := X))) (hs : (std t).length ≤ qs) (hi : (pubQ t).length ≤ qi) :
    ∑ v : K × X × X, wt pads v * hit (Bad (label v.1) (t.map (transEntry v.2))) ≤
      2 * qs * qi / ((Fintype.card K : ℝ)*m) := by
  classical
  let P (v : K × X × X) (i : Fin (std t).length) (j : Fin (pubQ t).length) :=
    hit (coll v.1 v.2 ((std t).get i) ((pubQ t).get j))
  have nn (v i j) : 0 ≤ P v i j := by simp [P,hit]; split <;> norm_num
  have cover (v : K × X × X) :
      hit (Bad (label v.1) (t.map (transEntry v.2))) ≤ ∑ i, ∑ j, P v i j := by
    by_cases h : Bad (label v.1) (t.map (transEntry v.2))
    · obtain ⟨i,j,hij⟩ := collision_pair v.1 v.2 t h
      have h₁ : P v i j ≤ ∑ j', P v i j' := Finset.single_le_sum (fun x _ => nn v i x) (Finset.mem_univ j)
      have h₂ : (∑ j', P v i j') ≤ ∑ i', ∑ j', P v i' j' :=
        Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => nn v x y) (Finset.mem_univ i)
      have hpij : P v i j = 1 := if_pos hij
      rw [show hit (Bad (label v.1) (t.map (transEntry v.2))) = 1 from if_pos h, ← hpij]
      exact h₁.trans h₂
    · simpa [hit,h] using Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
        Finset.sum_nonneg (s := Finset.univ) fun j _ => nn v i j)
  calc
    _ ≤ ∑ v, wt pads v * ∑ i, ∑ j, P v i j := Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (cover v) (by unfold wt; positivity)
    _ = ∑ i, ∑ j, ∑ v, wt pads v * P v i j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ _i : Fin (std t).length, ∑ _j : Fin (pubQ t).length, 2 / ((Fintype.card K : ℝ)*m) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mass_pair pads m hp _ _
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        _ ≤ (qs : ℝ) * (qi * (2 / ((Fintype.card K : ℝ)*m))) := by gcongr
        _ = _ := by ring

private theorem wt_sum (pads : PMF (X × X)) : ∑ v : K × X × X, wt pads v = 1 := by
  classical
  rw [Fintype.sum_prod_type]
  simp [wt, ← Finset.sum_div,
    Cslib.Probability.PMF.sum_toReal, Fintype.card_ne_zero]

private theorem bound (pads : PMF (X × X)) (ask : Ask (Option K) X) (test : List (Entry (Option K) X) → Prop)
    (q qs qi m : ℕ) (hp : PadBound pads m) (hl : Limited ask q qs qi) :
    |idealGame ask q test - realGame pads ask q test| ≤ 2 * qs * qi / ((Fintype.card K : ℝ)*m) := by
  classical
  let I := idealGame ask q test
  let r (v : K × X × X) := avg fun p : Tables K X => observe ask q test
      (visible v.2 (fun u => p (label v.1 u)))
  let b (v : K × X × X) (p : Tables (Option K) X) := hit (Bad (label v.1) ((log ask p q).map (transEntry v.2)))
  have hi : I = ∑ v : K × X × X, wt pads v * I := by rw [← Finset.sum_mul,wt_sum,one_mul]
  change |I - ∑ v, wt pads v * r v| ≤ _
  rw [hi,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v, |wt pads v * I - wt pads v * r v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v, wt pads v * avg (b v) := by
      apply Finset.sum_le_sum
      intro v _
      have hwt : 0 ≤ wt pads v := by unfold wt; positivity
      rw [← mul_sub,abs_mul,abs_of_nonneg hwt]
      exact mul_le_mul_of_nonneg_left (fixed v.1 v.2 ask q test) hwt
    _ = avg (fun p => ∑ v, wt pads v * b v p) := by
      simp only [avg,← mul_div_assoc, Finset.mul_sum,← Finset.sum_div]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      unfold avg
      have hn : 0 < (Fintype.card (Tables (Option K) X) : ℝ) := by exact_mod_cast Fintype.card_pos
      apply (div_le_iff₀ hn).mpr
      have he := Finset.sum_le_sum (s := (Finset.univ : Finset (Tables (Option K) X)))
        (fun p _ => mass_log pads m qs qi hp (log ask p q) (hl p).1 (hl p).2)
      simpa only [b,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] using he
end Foundations.IdealCipherWhitening

open Foundations.PermutationDomains Foundations.IdealCipherWhitening

theorem solution {K X C : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype C]
    (coins : PMF C) (pads : PMF (X × X)) (ask : C → Ask (Option K) X)
    (test : C → List (Entry (Option K) X) → Prop) (q qs qi m : ℕ)
    (hp : PadBound pads m) (hl : ∀ c, Limited (ask c) q qs qi) :
    |(∑ c, (coins c).toReal * idealGame (ask c) q (test c)) -
     (∑ c, (coins c).toReal * realGame pads (ask c) q (test c))| ≤
      2 * qs * qi / ((Fintype.card K : ℝ)*m) := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ c, (coins c).toReal * (2 * qs * qi / ((Fintype.card K : ℝ)*m)) := by
      apply Finset.sum_le_sum
      intro c _
      rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (bound pads (ask c) (test c) q qs qi m hp (hl c))
        ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul,Cslib.Probability.PMF.sum_toReal,one_mul]
