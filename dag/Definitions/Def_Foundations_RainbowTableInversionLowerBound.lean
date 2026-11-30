import Definitions.Def_Foundations_PermutationDomains
import Definitions.Def_Foundations_RainbowTable

/-! # A necessary online query cost for universal inversion

In an ideal length-preserving permutation model, a preprocessor makes P
forward queries and retains a summary of its transcript. An online procedure
receives the target digest and that summary and makes Q adaptive forward
queries. Uniform correctness over all permutations needs P+Q+1 at least the
domain size, even with unlimited local computation. The proof maintains a
permutation consistent with all answers for which the target preimage is
still unobserved. The theorem supplies a worst-case lower bound.
-/
namespace Foundations.RainbowTableInversionLowerBound
variable {X : Type} [Fintype X] [DecidableEq X]
abbrev Trace (X : Type) := List (X × X)
abbrev Ask (X : Type) := Trace X → X

def record (ask : Ask X) (f : Equiv.Perm X) : ℕ → Trace X
  | 0 => []
  | t+1 => let h := record ask f t
           let x := ask h
           (x,f x)::h

theorem length_record (ask : Ask X) (f : Equiv.Perm X) (t : ℕ) : (record ask f t).length=t := by
  induction t <;> simp [record, *]

theorem replay (ask : Ask X) (f g : Equiv.Perm X) (t : ℕ)
    (same : ∀ p ∈ record ask f t,g p.1=f p.1) :
    record ask g t=record ask f t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have eq := ih (fun p hp => same p (List.mem_cons_of_mem _ hp))
    simp only [record,eq,List.cons.injEq,true_and,and_true,Prod.mk.injEq]
    exact same _ (List.mem_cons_self ..)

def pool (h : Trace X) (x : X) := insert x (h.map Prod.fst).toFinset
theorem fresh (h : Trace X) (x : X) (room : h.length+1<Fintype.card X) :
    ∃ b : X,b≠x ∧ ∀ e ∈ h,e.1≠b := by
  have bound : (pool h x).card≤h.length+1 := (Finset.card_insert_le ..).trans
    (Nat.add_le_add_right (by simpa using List.toFinset_card_le (h.map Prod.fst)) 1)
  have pos : 0<(pool h x)ᶜ.card := by rw [Finset.card_compl];omega
  obtain ⟨b,hb⟩ := Finset.card_pos.mp pos
  rw [Finset.mem_compl] at hb
  simp only [pool,Finset.mem_insert,List.mem_toFinset,List.mem_map,not_or,not_exists,not_and] at hb
  exact ⟨b,hb.1,fun e he eq => hb.2 e he eq⟩

theorem evasive (ask : Ask X) (y : X) (t : ℕ) (room : t<Fintype.card X) :
    ∃ f : Equiv.Perm X,∀ e ∈ record ask f t, f e.1≠y := by
  induction t with
  | zero => exact ⟨Equiv.refl X,by simp [record]⟩
  | succ t ih =>
    obtain ⟨f,old⟩ := ih (by omega)
    let h := record ask f t
    let x := ask h
    by_cases hit : f x=y
    · obtain ⟨b,hb,before⟩ := fresh h x (by simpa [h,length_record] using room)
      let g := (Equiv.swap x b).trans f
      have agree (e : X × X) (he : e∈h) : g e.1=f e.1 := by
        have nx : e.1≠x := fun eq => old e he (eq ▸ hit)
        simp [g,Equiv.swap_apply_of_ne_of_ne nx (before e he)]
      have eq : record ask g t=h := replay ask f g t agree
      refine ⟨g,?_⟩
      rw [record,eq]
      intro e he
      rcases List.mem_cons.mp he with rfl|prev
      · change g x≠y
        simpa [g,←hit] using hb
      · exact (agree e prev).symm ▸ old e prev
    · exact ⟨f,fun e he => (List.mem_cons.mp he).elim (fun eq => eq ▸ hit) (old e)⟩

theorem impossible (ask : Ask X) (guess : Trace X → X) (y : X) (t : ℕ)
    (room : t+1<Fintype.card X) : ∃ f : Equiv.Perm X, f (guess (record ask f t))≠y := by
  obtain ⟨f,old⟩ := evasive ask y t (by omega)
  let h := record ask f t
  let x := guess h
  by_cases hit : f x=y
  · obtain ⟨b,hb,before⟩ := fresh h x (by simpa [h,length_record] using room)
    let g := (Equiv.swap x b).trans f
    have agree (e : X × X) (he : e∈h) : g e.1=f e.1 := by
      have nx : e.1≠x := fun eq => old e he (eq ▸ hit)
      simp [g,Equiv.swap_apply_of_ne_of_ne nx (before e he)]
    refine ⟨g,?_⟩
    rw [replay ask f g t agree]
    change g x≠y
    simpa [g,←hit] using hb
  · exact ⟨f,hit⟩

/-- The chronological boundary is reconstructed from the reverse-ordered log. -/
def combined {A : Type} (P : ℕ) (offline : Ask X) (keep : Trace X → A)
    (online : A → X → Ask X) (y : X) (h : Trace X) : X :=
  if h.length<P then offline h else
    online (keep (h.drop (h.length-P))) y (h.take (h.length-P))

theorem offline_prefix {A : Type} (P : ℕ) (off : Ask X) (keep : Trace X → A)
    (on : A → X → Ask X) (y : X) (f : Equiv.Perm X) (i : ℕ) (hi : i≤P) :
    record (combined P off keep on y) f i=record off f i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [record,ih (by omega),combined,length_record,show i<P by omega]

theorem splice {A : Type} (P : ℕ) (off : Ask X) (keep : Trace X → A)
    (on : A → X → Ask X) (y : X) (f : Equiv.Perm X) (Q : ℕ) :
    let h := record off f P
    record (combined P off keep on y) f (P+Q) = record (on (keep h) y) f Q ++ h := by
  intro h
  induction Q with
  | zero => simpa [record,h] using offline_prefix P off keep on y f P le_rfl
  | succ Q ih =>
    rw [Nat.add_succ,record,ih,record]
    simp [combined,h,length_record]

theorem online_cost {A : Type} (P Q : ℕ) (offline : Ask X) (keep : Trace X → A)
    (online : A → X → Ask X) (guess : A → X → Trace X → X) (y : X)
    (correct : ∀ f : Equiv.Perm X, let a := keep (record offline f P)
      f (guess a y (record (online a y) f Q))=y) : Fintype.card X≤P+Q+1 := by
  by_contra! small
  let finish (h : Trace X) := guess (keep (h.drop Q)) y (h.take Q)
  obtain ⟨f,fail⟩ := impossible (combined P offline keep online y) finish y (P+Q) small
  rw [splice] at fail
  have bad := correct f
  apply fail
  simpa [finish,length_record] using bad

abbrev Table := List (RainbowTable.Word × RainbowTable.Word)

theorem retained (n : ℕ) (tab : Table) (width : ∀ r ∈ tab,r.1.length=n ∧ r.2.length=n) :
    (RainbowTable.serialize tab).length=tab.length*(2*n) := by
  induction tab with
  | nil => simp [RainbowTable.serialize]
  | cons x xs ih =>
    have len := width x (by simp)
    have tail := ih (fun a ha => width a (by simp [ha]))
    change (x.1++x.2++RainbowTable.serialize xs).length=_
    simp [tail,len.1,len.2,Nat.succ_mul];omega

theorem table_budget (n rows chain Q : ℕ) (offline : Ask (Fin (2^n)))
    (keep : Trace (Fin (2^n)) → Table) (online : Table → Fin (2^n) → Ask (Fin (2^n)))
    (guess : Table → Fin (2^n) → Trace (Fin (2^n)) → Fin (2^n)) (y : Fin (2^n))
    (layout : ∀ f : Equiv.Perm (Fin (2^n)),let tab := keep (record offline f (rows*chain))
      tab.length=rows ∧ ∀ r ∈ tab, r.1.length=n ∧ r.2.length=n)
    (correct : ∀ f : Equiv.Perm (Fin (2^n)),let tab := keep (record offline f (rows*chain))
      f (guess tab y (record (online tab y) f Q))=y) :
    2^n-(rows*chain+1)≤Q ∧ ∀ f : Equiv.Perm (Fin (2^n)),
      (RainbowTable.serialize (keep (record offline f (rows*chain)))).length=rows*(2*n) := by
  have necessary := online_cost (rows*chain) Q offline keep online guess y correct
  rw [Fintype.card_fin] at necessary
  refine ⟨by omega,fun f => ?_⟩
  rw [retained n _ (layout f).2,(layout f).1]

end Foundations.RainbowTableInversionLowerBound
