import Definitions.Def_Foundations_GenericLogRange
import Definitions.Def_Foundations_GenericLogLink
import Definitions.Def_Foundations_NumberKit

/-! # Adaptive generic-group lower bound for discrete logarithms
Boneh–Shoup v0.6, Theorem 16.3. Compare test expectations under the symbolic and
real stateful interpreters. Each group operation needs at most three table entries.
Composition propagates prior collisions through every continuation.
-/

namespace Foundations.GenericLogLift
open Cslib Cslib.Probability RandomPermutation GenericLogSymbolic GenericLogLink Polynomial
variable {q : ℕ} [Fact q.Prime] {α β γ δ : Type}

noncomputable def E (μ : PMF α) (f : α → ENNReal) := ∑' x, μ x * f x

private theorem E_mono {μ : PMF α} {f g : α → ENNReal} (h : ∀ x ∈ μ.support, f x ≤ g x) :
    E μ f ≤ E μ g := by
  apply tsum_le_tsum
  intro x
  by_cases hx : x ∈ μ.support
  · exact mul_le_mul_right (h x hx) _
  · simp [(PMF.apply_eq_zero_iff ..).mpr hx]

private theorem E_zero {μ : PMF α} {f : α → ENNReal} (h : ∀ x ∈ μ.support, f x = 0) :
    E μ f = 0 := by
  unfold E
  apply tsum_eq_zero_iff.mpr
  intro x
  by_cases hx : x ∈ μ.support
  · simp [h x hx]
  · simp [(PMF.apply_eq_zero_iff ..).mpr hx]

theorem E_map (μ : PMF α) (g : α → β) (f : β → ENNReal) :
    E (μ.map g) f = E μ (fun x => f (g x)) := NumberKit.tsum_map_mul .. 

theorem E_bind (μ : PMF α) (g : α → PMF β) (f : β → ENNReal) :
    E (μ.bind g) f = E μ (fun x => E (g x) f) := NumberKit.tsum_bind_mul ..

theorem E_pure (x : α) (f : α → ENNReal) : E (PMF.pure x) f = f x := by
  classical simp [E,PMF.pure_apply]

structure Sim (a : F q) (project : α → β) (n : ℕ)
    (sym : StateT (St q) PMF α) (real : StateT (Cache (F q)) PMF β) : Prop where
  growth : ∀ s z, z ∈ (sym s).support → z.2.length ≤ s.length+n
  persists : ∀ s z, z ∈ (sym s).support → Bad a s → Bad a z.2
  law : ∀ s, s.length+n ≤ q → ¬ Bad a s →
    ∀ (f : α × St q → ENNReal) (g : β × Cache (F q) → ENNReal),
      (∀ x ∈ (sym s).support, Bad a x.2 → f x = 0) →
      (∀ x ∈ (sym s).support, ¬ Bad a x.2 → f x ≤ g (project x.1,evaluated a x.2)) →
      E (sym s) f ≤ E (real (evaluated a s)) g

theorem Sim.bind {a : F q} {p : α → β} {p' : γ → δ} {n m : ℕ}
    {sym : StateT (St q) PMF α} {real : StateT (Cache (F q)) PMF β}
    {cs : α → StateT (St q) PMF γ} {cr : β → StateT (Cache (F q)) PMF δ}
    (first : Sim a p n sym real) (next : ∀ x, Sim a p' m (cs x) (cr (p x))) :
    Sim a p' (n+m) (sym >>= cs) (real >>= cr) := by
  constructor
  · intro s z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    have h1 := first.growth s x hx
    have h2 := (next x.1).growth x.2 z hz
    omega
  · intro s z hz hb
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    exact (next x.1).persists x.2 z hz (first.persists s x hx hb)
  · intro s hc hs f g hf hg
    change E ((sym s).bind _) f ≤ E ((real _).bind _) g
    rw [E_bind,E_bind]
    apply first.law s (by omega) hs
    · intro x hx hb
      apply E_zero
      intro z hz
      exact hf z ((PMF.mem_support_bind_iff ..).mpr ⟨x,hx,hz⟩)
        ((next x.1).persists _ _ hz hb)
    · intro x hx hok
      have hlen := first.growth s x hx
      apply (next x.1).law _ (by omega) hok
      · exact fun z hz => hf z ((PMF.mem_support_bind_iff ..).mpr ⟨x,hx,hz⟩)
      · exact fun z hz => hg z ((PMF.mem_support_bind_iff ..).mpr ⟨x,hx,hz⟩)

theorem sim_pure (a : F q) (p : α → β) (x : α) (n : ℕ) :
    Sim a p n (pure x) (pure (p x)) := by
  constructor
  · intro s z hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    simp
  · intro s z hz
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact id
  · intro s hc h f g hf hg
    change E (PMF.pure _) _ ≤ E (PMF.pure _) _
    rw [E_pure,E_pure]
    exact hg (x,s) (by change (x,s) ∈ (PMF.pure (x,s)).support; simp) h

private theorem dom_mono {s t : St q} {a : F q} (h : domain s ⊆ domain t) :
    Bad a s → Bad a t := by
  classical
  simp only [Bad,GenericLog.collisions,Finset.mem_filter,Finset.mem_univ,true_and]
  exact fun hn hi => hn (hi.mono h)

private theorem label_dom (s : St q) (u : Aff q) (z : F q × St q)
    (hz : z ∈ (label (Function.Embedding.refl _) u s).support) :
    domain z.2 = insert u.val (domain s) ∧ z.2.length ≤ s.length+1 := by
  classical
  unfold label at hz
  split at hz
  · rename_i v hv
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    have hm : (u,v) ∈ s := by
      obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp hv
      simp
    have hm' : u.val ∈ domain s := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hm,rfl⟩)
    simp [hm']
  · obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    simp [domain]

theorem sim_label (a : F q) (u : Aff q) :
    Sim a id 1 (label (Function.Embedding.refl _) u)
      (RandomPermutation.answer (.forward (u.val.eval a))) := by
  classical
  constructor
  · exact fun s z hz => (label_dom s u z hz).2
  · intro s z hz
    exact dom_mono (by rw [(label_dom s u z hz).1]; exact Finset.subset_insert ..)
  · intro s hc h f g hf hg
    by_cases hinj : Set.InjOn (fun p : Polynomial (F q) => p.eval a) (insert u.val (domain s))
    · rw [← forward_eq a s u (by omega) hinj,E_map]
      apply E_mono
      intro x hx
      by_cases hb : Bad a x.2
      · rw [hf x hx hb]; exact bot_le
      · exact hg x hx hb
    · rw [E_zero (fun x hx => hf x hx (by
        simpa [Bad,GenericLog.collisions,(label_dom s u x hx).1] using hinj))]
      exact bot_le


private theorem resolve_dom (s : St q) (l : F q) (z : Option (Aff q) × St q)
    (hz : z ∈ (resolve (Function.Embedding.refl _) l s).support) :
    domain s ⊆ domain z.2 ∧ z.2.length ≤ s.length+1 := by
  classical
  unfold resolve at hz
  split at hz
  · split at hz
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz; simp
    · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      simp [domain]
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz; simp

abbrev RState (q : ℕ) := Cache (F q)
noncomputable def readR (l : F q) : StateT (RState q) PMF (Option (F q)) :=
  some <$> RandomPermutation.answer (.inverse l)

theorem sim_read (a l : F q) :
    Sim a (Option.map (fun u : Aff q => u.val.eval a)) 1
      (resolve (Function.Embedding.refl _) l) (readR l) := by
  constructor
  · exact fun s z hz => (resolve_dom s l z hz).2
  · exact fun s z hz => dom_mono (resolve_dom s l z hz).1
  · intro s hc h f g hf hg
    obtain ⟨J,h1,h2,hrel⟩ := inverse_step a s l (by omega)
    rw [← h1,E_map]
    change _ ≤ E ((_ : PMF (F q × Cache (F q))).map (fun z => (some z.1,z.2))) g
    rw [← h2,E_map,E_map]
    apply E_mono
    intro z hz
    have hx : z.1 ∈ (resolve (Function.Embedding.refl _) l s).support := by
      rw [← h1]; exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩
    by_cases hb : Bad a z.1.2
    · rw [hf _ hx hb]; exact bot_le
    · obtain ⟨heq,hcache⟩ := hrel z hz hb
      simpa [heq,hcache] using hg z.1 hx hb

noncomputable def opR (g : Cslib.Crypto.GenericGroup.GroupQuery q (F q)) :
    StateT (Cache (F q)) PMF (Cslib.Crypto.GenericGroup.GroupOracleSpec q (F q) g) :=
  match g with
  | .label b => RandomPermutation.answer (.forward b)
  | .op l r k j => do
    let u ← readR l
    let v ← readR r
    match u,v with
    | some b,some c => some <$> RandomPermutation.answer (.forward (k*b+j*c))
    | _,_ => pure none

theorem sim_op (a : F q) (z : Cslib.Crypto.GenericGroup.GroupQuery q (F q)) :
    Sim a id 3 (handler (Function.Embedding.refl _) z) (opR z) := by
  cases z with
  | label b =>
    have h : (con b).val.eval a = b := by simp [con]
    have hs := sim_label a (con b)
    rw [h] at hs
    exact ⟨fun s z hz => (hs.growth s z hz).trans (by omega), hs.persists,
      fun s hc => hs.law s (by omega)⟩
  | op l r k j =>
    let ps (u : Option (Aff q)) := u.map fun p => p.val.eval a
    let tailS (u v : Option (Aff q)) : StateT (St q) PMF (Option (F q)) :=
      match u,v with
      | some p,some b => some <$> label (Function.Embedding.refl _) (combine k j p b)
      | _,_ => pure none
    let tailR (u v : Option (F q)) : StateT (Cache (F q)) PMF (Option (F q)) :=
      match u,v with
      | some p,some b => some <$> RandomPermutation.answer (.forward (k*p+j*b))
      | _,_ => pure none
    have tail (u v) : Sim a id 1 (tailS u v) (tailR (ps u) (ps v)) := by
      cases u <;> cases v <;> try exact sim_pure a id none 1
      rename_i p b
      have hs := sim_label a (combine k j p b)
      have he : (combine k j p b).val.eval a = k*p.val.eval a + j*b.val.eval a := by simp [combine]
      rw [he] at hs
      have hh := hs.bind (m := 0) (cs := fun l => pure (some l))
        (cr := fun l => pure (some l)) (fun l => sim_pure a id (some l) 0)
      simpa only [tailS,tailR,ps,Option.map_some,Nat.add_zero,bind_pure_comp] using hh
    have hh := (sim_read a l).bind (cs := fun u => resolve (Function.Embedding.refl _) r >>= tailS u)
      (cr := fun u => readR r >>= tailR u) (fun u =>
        (sim_read a r).bind (cs := tailS u) (cr := tailR (ps u)) (tail u))
    convert hh using 1
    funext s
    simp only [handler,StateT.run_bind, PMF.monad_bind_eq_bind]
    congr 1; funext x; congr 1; funext y
    rcases x with ⟨x,sx⟩; rcases y with ⟨y,sy⟩; cases x <;> cases y <;> rfl

    rfl

open Cslib.Crypto.GenericGroup in
theorem programSim (a : F q) {P : OracleComp (GroupOracleSpec q (F q)) α} {T : ℕ}
    (hb : P.IsQueryBounded T) :
    Sim a id (3*T) (OracleComp.interpret (handler (Function.Embedding.refl _)) P)
      (OracleComp.interpret opR P) := by
  induction hb with
  | pure x n => simpa only [OracleComp.interpret_pure,id_eq] using sim_pure a id x (3*n)
  | liftBind z k n hc ih =>
    rw [OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_bind, OracleComp.interpret_query]
    exact (show 3 + 3*n = 3*(n+1) by omega) ▸ (sim_op a z).bind ih

theorem opR_eq (z : Cslib.Crypto.GenericGroup.GroupQuery q (F q)) :
    opR z = OracleComp.interpret RandomPermutation.answer
      (GenericLogLazy.relay (Function.Embedding.refl _) z) := by
  cases z with
  | label b => simp [opR,GenericLogLazy.relay]
  | op l r k j =>
    have hh (v : F q) : Function.partialInv (Function.Embedding.refl (F q)) v = some v := Function.partialInv_left (Function.Embedding.refl _).injective v
    simp [hh, opR, GenericLogLazy.relay, readR, bind_map_left, Function.partialInv_left]

theorem fullSim (a : F q) (A : GenericLogLazy.Adv q (F q)) (T : ℕ)
    (hA : ∀ g u, (A g u).IsQueryBounded T) :
    Sim a id (3*T+2)
      (do let g ← label (Function.Embedding.refl _) (con 1)
          let u ← label (Function.Embedding.refl _) (var q)
          OracleComp.interpret (handler (Function.Embedding.refl _)) (A g u))
      (OracleComp.interpret RandomPermutation.answer (GenericLogLazy.compiled (Function.Embedding.refl _) a A)) := by
  let hs (g u : F q) := OracleComp.interpret (handler (Function.Embedding.refl _)) (A g u)
  let hr (g u : F q) := OracleComp.interpret opR (A g u)
  have inner (g : F q) := (sim_label a (var q)).bind (cs := hs g) (cr := hr g)
    (fun u => programSim a (hA g u))
  have hh := (sim_label a (con 1)).bind
    (cs := fun g => label (Function.Embedding.refl _) (var q) >>= hs g)
    (cr := fun g => RandomPermutation.answer (.forward ((var q).val.eval a)) >>= hr g) inner
  simp only [con,var,Polynomial.eval_C,Polynomial.eval_X,id_eq] at hh
  rw [show 3*T+2 = 1+(1+3*T) by omega]
  simpa only [con,var,Function.Embedding.refl_apply,hs,hr,GenericLogLazy.compiled, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.interpret_interpret, ← opR_eq] using hh

theorem mass (μ : PMF α) (b : α → Bool) (t : Bool) :
    μ.map b t = E μ (fun x => if b x = t then 1 else 0) := by
  rw [PMF.map_apply]; unfold E
  congr 1; funext x; by_cases h : b x = t <;> simp_all only [eq_comm,if_true,if_false,mul_one,mul_zero]

private theorem flip_le {μ ν : PMF Bool} (h : μ false ≤ ν false) : ν true ≤ μ true := by
  have s (p : PMF Bool) : p true + p false = 1 := by
    simpa [tsum_fintype,add_comm] using p.tsum_coe
  rw [ENNReal.eq_sub_of_add_eq (ν.apply_ne_top _) (s ν),
      ENNReal.eq_sub_of_add_eq (μ.apply_ne_top _) (s μ)]
  exact tsub_le_tsub_left h 1

open Cslib.Probability in
theorem pointwise (a : F q) (A : GenericLogLazy.Adv q (F q)) (T : ℕ)
    (hA : ∀ g u, (A g u).IsQueryBounded T) (cap : 3*T+2 ≤ q) :
    (((PMF.uniformOfFintype (Equiv.Perm (F q))).bind fun π => GenericLogLazy.real π.toEmbedding a A).map
      (fun v => decide (v = a))) true ≤
    ((run (Function.Embedding.refl _) A).map fun z => decide (a ∈ insert z.1 (GenericLog.collisions (domain z.2)))) true := by
  classical
  let e := Function.Embedding.refl (F q)
  have hm := GenericLogLazy.map_embed e
  rw [permTupleKernel_eq] at hm
  have he := GenericLogLazy.real_eq_lazy e a A
  rw [← hm, PMF.bind_map] at he
  apply flip_le
  change _ ≤ ((((PMF.uniformOfFintype (Equiv.Perm (F q))).bind fun π => GenericLogLazy.real π.toEmbedding a A).map _) false)
  rw [show ((PMF.uniformOfFintype (Equiv.Perm (F q))).bind fun π => GenericLogLazy.real π.toEmbedding a A) =
    ((OracleComp.interpret RandomPermutation.answer (GenericLogLazy.compiled e a A)).run []).map Prod.fst from he,
    PMF.map_comp,mass,mass]
  apply (fullSim a A T hA).law [] (by simpa using cap) (by simp [Bad,domain,GenericLog.collisions])
  · intro x hx hb
    simp [Bad] at hb
    simp [hb]
  · intro x hx hb
    simp [Bad] at hb
    simp [hb,eq_comm]

noncomputable def win {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (e : F q ↪ S) (A : GenericLogLazy.Adv q S) : PMF Bool :=
  (PMF.uniformOfFintype (F q)).bind fun a =>
    ((@PMF.uniformOfFintype (F q ↪ S) _ ⟨e⟩).bind fun L => GenericLogLazy.real L a A).map
      fun v => decide (v = a)

theorem canonical {A : GenericLogLazy.Adv q (F q)} {T : ℕ}
    (hA : ∀ g u, (A g u).IsQueryBounded T) (cap : 3*T+2 ≤ q) :
    ((PMF.uniformOfFintype (F q)).bind fun a =>
      (((PMF.uniformOfFintype (Equiv.Perm (F q))).bind fun π => GenericLogLazy.real π.toEmbedding a A).map
      (fun v => decide (v = a)))) true ≤
    GenericLog.symbolicGame (transcript (Function.Embedding.refl _) A) true := by
  classical
  unfold GenericLog.symbolicGame transcript
  rw [PMF.bind_map]
  conv_rhs =>
    rw [show ((run (Function.Embedding.refl _) A).bind _) =
      ((PMF.uniformOfFintype (F q)).bind fun a =>
       (run (Function.Embedding.refl _) A).map fun z => decide (a ∈ insert z.1 (GenericLog.collisions (domain z.2)))) from
      by simp only [Function.comp_apply, PMF.map] at *; exact
        (PMF.bind_comm (run (Function.Embedding.refl _) A) (PMF.uniformOfFintype (F q))
         (fun z a => PMF.pure (decide (a ∈ insert z.1 (GenericLog.collisions (domain z.2))))))]
  rw [PMF.bind_apply,PMF.bind_apply]
  exact tsum_le_tsum (fun a => mul_le_mul_right (pointwise a A T hA cap) _)

theorem real_bound {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (e : F q ↪ S) (A : GenericLogLazy.Adv q S) (T : ℕ) (hA : ∀ g u, (A g u).IsQueryBounded T) :
    win e A true ≤ (((3*T+2).choose 2 + 1 : ℕ) : ENNReal) / q := by
  classical
  by_cases cap : 3*T+2 ≤ q
  · unfold win
    simp_rw [GenericLogRange.mixed_eq e _ A, PMF.map_bind]
    rw [PMF.bind_comm,PMF.bind_apply]
    calc
      _ ≤ ∑' L : F q ↪ S, (@PMF.uniformOfFintype (F q ↪ S) _ ⟨e⟩) L *
          ((((3*T+2).choose 2 + 1 : ℕ) : ENNReal) / q) := by
        apply tsum_le_tsum
        intro L
        apply mul_le_mul_right
        have hb := GenericLogRange.bounded L A T hA
        simpa only [PMF.map_bind] using (canonical hb cap).trans (symbolicBound _ _ T hb)
      _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
  · apply (PMF.coe_le_one _ _).trans
    have hn : q ≤ (3*T+2).choose 2 + 1 := by
      rw [Nat.choose_two_right]
      have ha : (3*T+2)-1 = 3*T+1 := by omega
      rw [ha]
      nlinarith [Nat.mod_add_div ((3*T+2)*(3*T+1)) 2, Nat.mod_lt ((3*T+2)*(3*T+1)) (by decide : 0<2)]
    calc
      1 = (q : ENNReal) / q := (ENNReal.div_self (by exact_mod_cast (Fact.out : Nat.Prime q).ne_zero) (by simp)).symm
      _ ≤ _ := ENNReal.div_le_div_right (by exact_mod_cast hn) _

end Foundations.GenericLogLift
