import Definitions.Def_Foundations_SpongeCheck

/-! # Collision probability for the padded sponge against a uniform bidirectional permutation -/
namespace Foundations.SpongeSampling
open Cslib Cslib.Probability Cslib.RandomPermutation Cslib.OracleComp Cslib.Crypto Cslib.Crypto.Sponge
open scoped ENNReal
variable {r c v : ℕ}
def ratePrefix (hv : v ≤ r) (z : State r c) : BitString v := z.1 ∘ Fin.castLE hv

theorem uniform_prefix (hv : v ≤ r) :
    (PMF.uniformOfFintype (State r c)).map (ratePrefix hv) = PMF.uniformOfFintype (BitString v) := by
  let e : Fin v ↪ Fin r := ⟨Fin.castLE hv,fun _ _ h => Fin.ext (congrArg (Fin.val (n := r)) h)⟩
  calc _ = ((PMF.uniformOfFintype (State r c)).map Prod.fst).map (fun f => f ∘ e) := by rw [PMF.map_comp]; rfl
       _ = _ := by rw [PMF.uniformOfFintype_prod_map_fst]; exact PMF.uniformOfFintype_pi_map_comp_embedding e

def collision (π : Equiv.Perm (State r c)) (p : Program (State r c) Messages) (hv : v ≤ r) (k : ℕ) :=
  let z := det π p
  z.1 ≠ z.2 ∧ hash π (ratePrefix hv) (k+1) z.1 = hash π (ratePrefix hv) (k+1) z.2

theorem implies_bad (π : Equiv.Perm (State r c)) (p : Program (State r c) Messages)
    (hr : 0 < r) (hv : v ≤ r) (k : ℕ) (hc : collision π p hv k) :
    let log := (det π (logged (clean (check p) []) [])).2
    bad (ratePrefix hv) [] log ∨ bad Prod.snd [0] log := by
  intro log
  let F := fun x : State r c => (.forward x,π x) ∈ log
  let I := fun x : State r c => (.inverse (π x),x) ∈ log
  by_contra! hh
  obtain ⟨hu,hc'⟩ := hh
  have unique (f : State r c → BitString v) (h : ¬ bad f [] log) :
      ∀ a ∈ log, ∀ b ∈ log, f a.2 = f b.2 → a = b := by
    apply List.inj_on_of_nodup_map
    simpa [bad] using h
  have hcN : ((log.map (fun e : Entry (State r c) => e.2.2))++[0]).Nodup := by simpa [bad] using hc'
  obtain ⟨nj,_,dis⟩ := List.nodup_append.mp hcN
  have inj := List.inj_on_of_nodup_map nj
  have nz (e : Entry (State r c)) (h : e ∈ log) : e.2.2 ≠ 0 := dis _ (List.mem_map_of_mem h) 0 (by simp)
  rcases SpongeTrace.bad hr π (ratePrefix hv) F I k hc.1 hc.2 (checked π p) with h|h|h|h|h
  · obtain ⟨x,y,hx,hy,ne,eq⟩ := h
    exact ne (π.injective (congrArg Prod.snd (unique _ hu _ hx _ hy eq)))
  · obtain ⟨x,hx,eq⟩ := h
    exact nz _ hx eq
  · obtain ⟨x,y,hx,hy,ne,eq⟩ := h
    exact ne (π.injective (congrArg Prod.snd (inj hx hy eq)))
  · obtain ⟨x,hx,eq⟩ := h
    exact nz _ hx eq
  · obtain ⟨x,y,hx,hy,eq⟩ := h
    have contra := congrArg Prod.fst (inj hx hy eq)
    cases contra

theorem probability (hr : 0 < r) (hv : v ≤ r) (k Q : ℕ) (p : Program (State r c) Messages)
    (budget : IsQueryBounded (check p) Q) :
    (PMF.uniformOfFintype (Equiv.Perm (State r c))).toOuterMeasure {π | collision π p hv k} ≤
      (Q.choose 2 : ℝ≥0∞) * (2^v : ℝ≥0∞)⁻¹ +
      ((Q + Q.choose 2 : ℕ) : ℝ≥0∞) * (2^c : ℝ≥0∞)⁻¹ +
      (Q.choose 2 : ℝ≥0∞) * ((2^r * 2^c : ℝ≥0∞))⁻¹ := by
  let E : Set (Messages × List (Entry (State r c))) := {z | bad (ratePrefix hv) [] z.2}
  let F : Set (Messages × List (Entry (State r c))) := {z | bad Prod.snd [0] z.2}
  have h := switch (check p) Q budget (E ∪ F)
  have spec := iid_bound (clean (check p) []) (clean_budget budget []) (ratePrefix hv) (uniform_prefix hv) [] (by simp)
  have cap := iid_bound (clean (check p) []) (clean_budget budget []) Prod.snd PMF.uniformOfFintype_prod_map_snd [0] (by simp)
  refine (le_trans (MeasureTheory.measure_mono (fun _ hit => implies_bad _ p hr hv k hit)) h).trans ?_
  refine add_le_add ((MeasureTheory.measure_union_le E F).trans (add_le_add ?_ ?_)) ?_
  · simpa [BitString,E] using spec
  · simpa [BitString,F] using cap
  · simp [State,BitString]
end Foundations.SpongeSampling
