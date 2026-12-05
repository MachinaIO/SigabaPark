import Definitions.Def_Foundations_GenericLogSymbolic

/-! # Local comparison between the evaluated symbolic table and the lazy permutation cache
Boneh–Shoup v0.6, Theorem 16.3, Games 1–2. With capacity for a fresh entry, forward
lookup is exact when evaluation is injective after inserting the requested expression.
For a backward query the joint law has the actual oracle marginals, and if the new
symbolic table has no collision then both answers and updated caches agree under evaluation.
-/

namespace Foundations.GenericLogLink
open Cslib Cslib.Probability RandomPermutation GenericLogSymbolic Polynomial
variable {q : ℕ} [Fact q.Prime]

abbrev St (q : ℕ) := Tab q (F q)
def evaluated (a : F q) (s : St q) : Cache (F q) :=
  s.map fun t => (t.1.val.eval a,t.2)

def Bad (a : F q) (s : St q) := a ∈ GenericLog.collisions (domain s)

private theorem lookup_fwd (a : F q) (s : St q) (u : Aff q)
    (inj : Set.InjOn (fun f : Polynomial (F q) => f.eval a) (insert u.val (domain s))) :
    (evaluated a s).lookup (u.val.eval a) = s.lookup u := by
  classical
  induction s with
  | nil => rfl
  | cons h s ih =>
    have hind : Set.InjOn (fun f : Polynomial (F q) => f.eval a) (insert u.val (domain s)) :=
      inj.mono (by simp [domain]; grind)
    have he : u.val.eval a = h.1.val.eval a ↔ u = h.1 := by
      refine ⟨fun e => Subtype.ext (inj (by simp) (by simp [domain]) e), fun e => e ▸ rfl⟩
    obtain ⟨f,l⟩ := h
    by_cases eq : u = f
    · simp [evaluated, List.lookup_cons, eq]
    · have hev : u.val.eval a ≠ f.val.eval a := fun e => eq (he.mp e)
      simpa [evaluated,List.lookup_cons,beq_eq_false_iff_ne.mpr eq,beq_eq_false_iff_ne.mpr hev] using ih hind

private theorem lookup_back (a : F q) (s : St q) (l : F q) :
    invLookup (evaluated a s) l = ((s.map Prod.swap).lookup l).map (fun u => u.val.eval a) := by
  induction s with
  | nil => rfl
  | cons h s ih =>
    obtain ⟨f,v⟩ := h
    by_cases eq : l = v
    · subst v; simp [evaluated,invLookup,List.lookup_cons]
    · simpa [evaluated,invLookup,List.lookup_cons,beq_eq_false_iff_ne.mpr eq] using ih

private theorem range_eq (a : F q) (s : St q) :
    unusedRange (evaluated a s) = Finset.univ.filter fun l => l ∉ s.map Prod.snd := by
  ext l
  simp [invLookup_eq_none_iff,evaluated,ne_comm] <;> grind

private theorem domain_eq (a : F q) (s : St q) :
    unusedDomain (evaluated a s) = evalFree a s := by
  classical
  ext v
  simp [lookup_eq_none_iff,evalFree,domain,evaluated,ne_comm] <;> grind

/-- A fresh coordinate exists whenever fewer than q permutation entries have been exposed. -/
private theorem fresh {s : List (F q)} (h : s.length < q) :
    (Finset.univ.filter fun l => l ∉ s).Nonempty := by
  have hc : s.toFinset.card < (Finset.univ : Finset (F q)).card := by
    simpa [F] using (List.toFinset_card_le s).trans_lt h
  obtain ⟨l,_,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨l,by simpa using hl⟩

private theorem notBad (a : F q) (s : St q) :
    ¬ Bad a s ↔ Set.InjOn (fun f : Polynomial (F q) => f.eval a) (domain s) := by
  classical simp [Bad,GenericLog.collisions]

/-- If the new formal expression introduces no evaluation collision, the symbolic label
step mapped to concrete cache entries is exactly a forward query on the lazy permutation. -/
theorem forward_eq (a : F q) (s : St q) (u : Aff q) (capacity : s.length < q)
    (inj : Set.InjOn (fun f : Polynomial (F q) => f.eval a) (insert u.val (domain s))) :
    (label (Function.Embedding.refl (F q)) u s).map (fun z => (z.1,evaluated a z.2)) =
      RandomPermutation.answer (.forward (u.val.eval a)) (evaluated a s) := by
  classical
  have hr := fresh (s := s.map Prod.snd) (by simpa using capacity)
  simp only [label, RandomPermutation.answer, lookup_fwd a s u inj,range_eq]
  cases h : s.lookup u with
  | some v => simp
  | none =>
    simp only [Finset.map_refl, pick, dif_pos hr,PMF.map_comp]
    rfl


/-- Whole inverse permutation query, including cache hits, new labels and the updated tables. -/
theorem inverse_step (a : F q) (s : St q) (l : F q) (capacity : s.length < q) :
    ∃ J : PMF ((Option (Aff q) × St q) × (F q × Cache (F q))),
      J.map Prod.fst = resolve (Function.Embedding.refl (F q)) l s ∧
      J.map Prod.snd = RandomPermutation.answer (.inverse l) (evaluated a s) ∧
      ∀ z ∈ J.support, ¬ Bad a z.1.2 →
        z.1.1.map (fun u => u.val.eval a) = some z.2.1 ∧ evaluated a z.1.2 = z.2.2 := by
  classical
  have hl : l ∈ Set.range (Function.Embedding.refl (F q)) := ⟨l,rfl⟩
  simp only [resolve, if_pos hl, RandomPermutation.answer,lookup_back]
  cases hs : (s.map Prod.swap).lookup l with
  | some u =>
    refine ⟨PMF.pure ((some u,s), (u.val.eval a,evaluated a s)), by simp, by simp, ?_⟩
    intro z hz _
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact ⟨rfl,rfl⟩
  | none =>
    have hr : (evalFree a s).Nonempty := by
      obtain ⟨v,hv⟩ := fresh (s := (evaluated a s).map Prod.fst)
        (by simpa [evaluated] using capacity)
      refine ⟨v,?_⟩
      rw [← domain_eq,mem_unusedDomain_iff,lookup_eq_none_iff]
      intro t ht he
      exact (Finset.mem_filter.mp hv).2 (List.mem_map.mpr ⟨t,ht,he⟩)
    obtain ⟨J,h1,h2,hbad⟩ := inverse_coupling a s hr
    let left (v : F q) : Option (Aff q) × St q := (some (con v), (con v,l)::s)
    let right (v : F q) : F q × Cache (F q) := (v,(v,l)::evaluated a s)
    refine ⟨J.map (fun z => (left z.1,right z.2)), ?_, ?_, ?_⟩
    · rw [PMF.map_comp]
      change J.map (left ∘ Prod.fst) = _
      rw [← PMF.map_comp,h1]
      unfold pick
      change _ = (if h : (formalFree s).Nonempty then PMF.uniformOfFinset (formalFree s) h else PMF.pure (0 : F q)).map left
      rw [dif_pos (hr.mono (evalFree_subset a s))]
    · rw [PMF.map_comp]
      change J.map (right ∘ Prod.snd) = _
      rw [← PMF.map_comp,h2,domain_eq]
      simp only [Option.map_none,dif_pos hr]
      rfl
    · intro z hz hn
      obtain ⟨⟨u,v⟩,hu,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      have eq : u = v := by
        by_contra ne
        have hc := hbad (u,v) hu ne
        exact hn (by simpa [Bad,domain,left,con] using hc)
      subst v
      simp [left,right,evaluated,con]

end Foundations.GenericLogLink
