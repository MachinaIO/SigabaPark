import CslibFrontier.Probability.PMF.UniformSubset
import Mathlib.Algebra.Field.ZMod
import Definitions.Def_Foundations_GenericLogLazy

/-! # Symbolic generic-group transcripts
Boneh–Shoup v0.6, Theorem 16.3, Game 2, pp. 694–695. For a fixed set of valid labels
(the image of an injection), the oracle assigns labels to affine polynomials and resolves
unknown valid input labels to fresh constants. The adversary can present arbitrary labels.
The exponent is absent from this oracle. The final formal domain has size at most 3T+2.
For the fresh inverse-query transition, resampling gives an exact coupling with the
uniform evaluated exponent outside the represented exponents. If it changes the symbolic
draw, the newly added polynomial collides with an existing one at the secret exponent.
-/

namespace Foundations.GenericLogSymbolic
open Cslib Cslib.Probability Cslib.Crypto.GenericGroup Polynomial
variable {q : ℕ} [Fact q.Prime] {S : Type} [Fintype S] [DecidableEq S]

abbrev F (q : ℕ) := ZMod q
abbrev Aff (q : ℕ) := {p : Polynomial (F q) // p.natDegree ≤ 1}
abbrev Tab (q : ℕ) (S : Type) := List (Aff q × S)

noncomputable def con (v : F q) : Aff q := ⟨C v, by simp⟩
noncomputable def var (q : ℕ) [Fact q.Prime] : Aff q := ⟨X, by simp⟩
noncomputable def combine (k j : F q) (u v : Aff q) : Aff q :=
  ⟨C k*u.val + C j*v.val, natDegree_add_le_of_degree_le
    ((natDegree_C_mul_le ..).trans u.property) ((natDegree_C_mul_le ..).trans v.property)⟩

/-- Draw from the remaining choices. The fallback totalizes the oracle on exhaustion. -/
noncomputable def pick {U : Type} (s : Finset U) (fallback : U) : PMF U :=
  if h : s.Nonempty then PMF.uniformOfFinset s h else PMF.pure fallback

/-- Labels of new formal expressions are sampled without replacement from the fixed valid range. -/
noncomputable def label (e : F q ↪ S) (u : Aff q) (s : Tab q S) : PMF (S × Tab q S) := by
  classical exact
    match s.lookup u with
    | some l => PMF.pure (l,s)
    | none => (pick ((Finset.univ.map e).filter fun l => l ∉ s.map Prod.snd) (e 0)).map
        fun l => (l,(u,l)::s)

/-- A previously unseen valid label represents a constant exponent sampled from the constants
which have not appeared in the symbolic table. Labels outside the valid range are rejected. -/
noncomputable def resolve (e : F q ↪ S) (l : S) (s : Tab q S) :
    PMF (Option (Aff q) × Tab q S) := by
  classical exact
    if l ∈ Set.range e then
      match (s.map Prod.swap).lookup l with
      | some u => PMF.pure (some u,s)
      | none => (pick (Finset.univ.filter fun v => con v ∉ s.map Prod.fst) 0).map
          fun v => (some (con v), (con v,l)::s)
    else PMF.pure (none,s)

noncomputable def handler (e : F q ↪ S) :
    (g : GroupQuery q S) → StateT (Tab q S) PMF (GroupOracleSpec q S g)
  | .label v => label e (con v)
  | .op l r k j => fun s => (resolve e l s).bind fun x =>
      (resolve e r x.2).bind fun y =>
        match x.1, y.1 with
        | some u, some v => (label e (combine k j u v) y.2).map fun z => (some z.1,z.2)
        | _, _ => PMF.pure (none,y.2)

noncomputable def run (e : F q ↪ S) (A : GenericLogLazy.Adv q S) :
    PMF (F q × Tab q S) :=
  (label e (con 1) []).bind fun g => (label e (var q) g.2).bind fun u =>
    (OracleComp.interpret (handler e) (A g.1 u.1)).run u.2

private theorem label_size (e : F q ↪ S) (u : Aff q) (s : Tab q S) (r : S × Tab q S)
    (hr : r ∈ (label e u s).support) : r.2.length ≤ s.length+1 := by
  unfold label at hr
  split at hr
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hr; simp
  · obtain ⟨l,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr; simp

private theorem resolve_size (e : F q ↪ S) (l : S) (s : Tab q S) (r : Option (Aff q) × Tab q S)
    (hr : r ∈ (resolve e l s).support) : r.2.length ≤ s.length+1 := by
  unfold resolve at hr
  split at hr
  · split at hr
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hr; simp
    · obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr; simp
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hr; simp

private theorem handler_size (e : F q ↪ S) (g : GroupQuery q S) (s : Tab q S)
    (r : GroupOracleSpec q S g × Tab q S) (hr : r ∈ (handler e g s).support) :
    r.2.length ≤ s.length + 3 := by
  cases g with
  | label v => have := label_size e (con v) s r hr; omega
  | op l d k j =>
    obtain ⟨x,hx,z⟩ := (PMF.mem_support_bind_iff ..).mp hr
    obtain ⟨y,hy,hz⟩ := (PMF.mem_support_bind_iff ..).mp z
    have h1 := resolve_size e l s x hx
    have h2 := resolve_size e d x.2 y hy
    split at hz
    · obtain ⟨pair,hm,eq⟩ := (PMF.mem_support_map_iff ..).mp hz
      have h3 := label_size e _ y.2 pair hm
      rw [← eq]
      simp only; omega
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz; simp only; omega

theorem size_bound (e : F q ↪ S) (A : GenericLogLazy.Adv q S) (T : ℕ)
    (hA : ∀ g u, (A g u).IsQueryBounded T) (r : F q × Tab q S)
    (hr : r ∈ (run e A).support) : r.2.length ≤ 3*T+2 := by
  obtain ⟨g,hg,rest⟩ := (PMF.mem_support_bind_iff ..).mp hr
  obtain ⟨u,hu,hr⟩ := (PMF.mem_support_bind_iff ..).mp rest
  have init1 := label_size e (con 1) [] g hg
  have init2 := label_size e (var q) g.2 u hu
  have budget {β : Type} {P : OracleComp (GroupOracleSpec q S) β} {n : ℕ}
      (h : P.IsQueryBounded n) : OracleComp.IsCostBounded (fun _ => 3) P (3*n) := by
    induction h with
    | pure a n => exact .pure _ _
    | liftBind z c n h ih =>
      exact (show 3*n+3=3*(n+1) by omega) ▸ OracleComp.IsCostBounded.liftBind _ _ _ ih
  have hrun := (budget (hA g.1 u.1)).measure_le (handler e) List.length
    (fun z s a s' h => handler_size e z s (a,s') h) hr
  simp only [List.length_nil] at init1
  omega


noncomputable def domain (s : Tab q S) : Finset (Polynomial (F q)) :=
  (s.map fun t => t.1.val).toFinset

noncomputable def formalFree (s : Tab q S) : Finset (F q) :=
  Finset.univ.filter fun v => con v ∉ s.map Prod.fst

noncomputable def evalFree (a : F q) (s : Tab q S) : Finset (F q) := by
  classical exact Finset.univ.filter fun v => v ∉ (domain s).image (fun p => p.eval a)

theorem evalFree_subset (a : F q) (s : Tab q S) : evalFree a s ⊆ formalFree s := by
  classical
  intro v hv
  rw [formalFree, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun hm => ?_⟩
  obtain ⟨⟨u,l⟩,hu,he⟩ := List.mem_map.mp hm
  change u = con v at he
  subst u
  apply (Finset.mem_filter.mp hv).2
  apply Finset.mem_image.mpr
  refine ⟨C v,?_,by simp⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hu,rfl⟩)

theorem resample_collision (a v : F q) (s : Tab q S) (hv : v ∈ formalFree s)
    (hit : v ∉ evalFree a s) :
    a ∈ GenericLog.collisions (insert (C v) (domain s)) := by
  classical
  simp only [evalFree,Finset.mem_filter,Finset.mem_univ,true_and,not_not] at hit
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hit
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,fun hi => ?_⟩
  have eq : p = C v := hi (Finset.mem_insert_of_mem hp) (Finset.mem_insert_self ..)
    (by simpa using he)
  obtain ⟨⟨u,l⟩,hu,hp'⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  exact (Finset.mem_filter.mp hv).2 (List.mem_map.mpr ⟨_,hu,Subtype.ext (hp'.trans eq)⟩)

noncomputable def transcript (e : F q ↪ S) (A : GenericLogLazy.Adv q S) :=
  (run e A).map fun r => (domain r.2, r.1)

theorem transcript_inv (e : F q ↪ S) (A : GenericLogLazy.Adv q S) (T : ℕ)
    (hq : ∀ g u, (A g u).IsQueryBounded T) :
    ∀ r ∈ (transcript e A).support, r.1.card ≤ 3*T+2 ∧ ∀ f ∈ r.1, f.natDegree ≤ 1 := by
  intro r hr
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  constructor
  · calc
      _ ≤ _ := List.toFinset_card_le _
      _ ≤ _ := by simpa using size_bound e A T hq x hx
  · intro f hf
    obtain ⟨⟨u,l⟩,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    exact u.property


/-- Exact joint law for resolving a fresh valid label. Keep the symbolic constant unless it
coincides with an already represented evaluated exponent. In that case resample on the
real side; the augmented formal table then exhibits a collision. -/
theorem inverse_coupling (a : F q) (s : Tab q S) (hr : (evalFree a s).Nonempty) :
    ∃ J : PMF (F q × F q),
      J.map Prod.fst = PMF.uniformOfFinset (formalFree s) (hr.mono (evalFree_subset a s)) ∧
      J.map Prod.snd = PMF.uniformOfFinset (evalFree a s) hr ∧
      ∀ x ∈ J.support, x.1 ≠ x.2 → a ∈ GenericLog.collisions (insert (C x.1) (domain s)) := by
  classical
  let sym := PMF.uniformOfFinset (formalFree s) (hr.mono (evalFree_subset a s))
  let real := PMF.uniformOfFinset (evalFree a s) hr
  let k (v : F q) := if v ∈ evalFree a s then PMF.pure v else real
  refine ⟨sym.bind (fun v => (k v).map (v, ·)), ?_, ?_, ?_⟩
  · exact PMF.map_fst_bind_pair _ _
  · rw [PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    change (sym.bind (fun v => (k v).map id)) = real
    simp only [PMF.map_id]
    exact PMF.unifOn_rehash_eq (evalFree_subset a s) _ hr
  · intro x hx hne
    obtain ⟨v,hv,hpair⟩ := (PMF.mem_support_bind_iff ..).mp hx
    obtain ⟨r,hr',rfl⟩ := (PMF.mem_support_map_iff ..).mp hpair
    apply resample_collision a v s
    · by_contra hn
      have hz : sym v = 0 := by simp [sym,PMF.uniformOfFinset_apply,hn]
      exact (PMF.mem_support_iff ..).mp hv hz
    · intro hgood
      simp [k,hgood] at hr'
      exact hne hr'.symm

theorem symbolicBound
    {q : ℕ} [Fact q.Prime] {S : Type} [Fintype S] [DecidableEq S]
    (e : ZMod q ↪ S) (A : GenericLogLazy.Adv q S) (T : ℕ)
    (hA : ∀ g u, (A g u).IsQueryBounded T) :
    GenericLog.symbolicGame (GenericLogSymbolic.transcript e A) true ≤
      (((3*T+2).choose 2 + 1 : ℕ) : ENNReal) / q := by
  classical
  let D := GenericLogSymbolic.transcript e A
  let bound : ENNReal := (((3*T+2).choose 2 + 1 : ℕ) : ENNReal) / q
  change GenericLog.symbolicGame D true ≤ bound
  unfold GenericLog.symbolicGame
  rw [PMF.bind_apply]
  calc
    _ ≤ ∑' r, D r * bound := by
      apply tsum_le_tsum
      intro r
      by_cases hr : r ∈ D.support
      · apply mul_le_mul_right
        have inv := GenericLogSymbolic.transcript_inv e A T hA r hr
        rw [← PMF.toOuterMeasure_apply_singleton,
          PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
        have hf : (Finset.univ.filter fun a : ZMod q =>
            a ∈ (fun a => decide (a ∈ insert r.2 (GenericLog.collisions r.1))) ⁻¹'
              ({true} : Set Bool)) = insert r.2 (GenericLog.collisions r.1) := by ext; simp
        rw [hf, ZMod.card]
        apply ENNReal.div_le_div_right
        exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((GenericLog.card_collisions r.1 inv.2).trans (Nat.choose_le_choose 2 inv.1)) 1)
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hr]
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Foundations.GenericLogSymbolic
