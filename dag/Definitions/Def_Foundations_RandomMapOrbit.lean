import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! Exact birthday law for the iterates of one uniformly sampled function,
started at a uniformly sampled point. Repeated inputs use the same function
value throughout. The calculation concerns visits, without assumptions about
a concrete group partition or success of discrete-log recovery. -/
namespace Foundations.RandomMapOrbit
variable {X : Type} [Fintype X] [DecidableEq X]
def trace (m : ℕ) (p : X × (X → X)) (i : Fin (m+1)) : X := p.2^[i.val] p.1
abbrev Good (X : Type) (m : ℕ) := {p : X × (X → X) // Function.Injective (trace m p)}
def sources {m : ℕ} (e : Fin (m+1) ↪ X) : Fin m ↪ X :=
  ⟨fun i => e i.castSucc,fun _ _ eq => Fin.castSucc_injective _ (e.injective eq)⟩
noncomputable def overwrite {m : ℕ} (e : Fin m ↪ X) (v : Fin m → X) (f : X → X) (x : X) : X :=
  if h : ∃ i,e i=x then v h.choose else f x

theorem at_source {m : ℕ} (e : Fin m ↪ X) (v : Fin m → X) (f : X → X) (i : Fin m) :
    overwrite e v f (e i)=v i := by
  classical
  unfold overwrite
  split
  · rename_i h;rw [e.injective h.choose_spec]
  · exact False.elim (by grind)

noncomputable def exchange (m : ℕ) :
    (Good X m × (Fin m → X)) ≃ ((Fin (m+1) ↪ X) × (X → X)) := by
  classical
  let path (p : Good X m) : Fin (m+1) ↪ X := ⟨trace m p.val,p.property⟩
  let step (e : Fin (m+1) ↪ X) (f : X → X) := overwrite (sources e) (fun i => e i.succ) f
  have follows (e : Fin (m+1) ↪ X) (f : X → X) (i : Fin (m+1)) :
      trace m (e 0,step e f) i=e i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      change (step e f)^[i.val+1] (e 0)=_
      rw [Function.iterate_succ_apply',show (step e f)^[i.val] (e 0)=e i.castSucc from ih]
      exact at_source (sources e) _ _ i
  let pack (e : Fin (m+1) ↪ X) (f : X → X) : Good X m :=
    ⟨(e 0,step e f), fun i j he => e.injective (by rwa [← follows e f i,← follows e f j])⟩
  have back (e : Fin (m+1) ↪ X) (f : X → X) : path (pack e f)=e :=
    Function.Embedding.ext (follows e f)
  refine ⟨fun v => (path v.1,overwrite (sources (path v.1)) v.2 v.1.val.2),
    fun v => (pack v.1 v.2,fun i => v.2 (sources v.1 i)),?_,?_⟩
  · rintro ⟨p,v⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · funext x
        by_cases h : ∃ i,sources (path p) i=x
        · obtain ⟨i,rfl⟩ := h
          change step (path p) _ (sources (path p) i)=_
          dsimp only [step];rw [at_source]
          exact Function.iterate_succ_apply' .. 
        · simp [pack,step,overwrite,h]
    · funext i;exact at_source .. 
  · rintro ⟨e,f⟩
    apply Prod.ext
    · exact back e f
    · change overwrite (sources (path (pack e f))) (fun i => f (sources e i)) (step e f)=f
      rw [back]
      funext x
      by_cases h : ∃ i,sources e i=x
      · obtain ⟨i,rfl⟩ := h;rw [at_source]
      · simp [step,overwrite,h]

theorem cardinality (m : ℕ) :
    Nat.card (Good X m)*(Fintype.card X)^m =
      (Fintype.card X).descFactorial (m+1)*(Fintype.card X)^(Fintype.card X) := by
  classical
  simpa [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun] using
    Nat.card_congr (exchange (X:=X) m)

private theorem factorial_bound (q m : ℕ) :
    q.descFactorial m * (2*q + m*(m-1)) ≤ 2*q*q^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ,pow_succ]
    by_cases small : m≤q
    · have eq : q-m+m=q := Nat.sub_add_cancel small
      have pred : m*(m-1)+m=m*m := by cases m <;> simp <;> ring
      have h : (q-m)*(2*q+(m+1)*m) ≤ q*(2*q+m*(m-1)) := by
        nlinarith only [congrArg (fun x : ℕ => x*(2*q+(m+1)*m)) eq,
          congrArg (fun x : ℕ => q*x) pred,Nat.zero_le (m*m*(m+1))]
      change (q-m)*q.descFactorial m*(2*q+(m+1)*m)≤_
      calc
        _ = q.descFactorial m*((q-m)*(2*q+(m+1)*m)) := by ring
        _ ≤ q*(q.descFactorial m*(2*q+m*(m-1))) := by simpa only [mul_left_comm,mul_assoc,mul_comm] using Nat.mul_le_mul_left (q.descFactorial m) h
        _ ≤ _ := by simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left q ih
    · simp [Nat.sub_eq_zero_of_le (by omega : q≤m)]

theorem half [Nonempty X] (m : ℕ) (threshold : 2*Fintype.card X≤(m+1)*m) :
    2*Nat.card (Good X m) ≤ Nat.card (X × (X → X)) := by
  classical
  let q := Fintype.card X
  have hq : 0<q := Fintype.card_pos
  have fact := factorial_bound q (m+1)
  simp only [Nat.add_sub_cancel,pow_succ] at fact
  have h : 2*q.descFactorial (m+1) ≤ q^(m+1) := by
    apply Nat.le_of_mul_le_mul_left (c:=2*q) _ (by positivity)
    calc
      2*q*(2*q.descFactorial (m+1)) ≤ q.descFactorial (m+1)*(2*q+(m+1)*m) := by nlinarith only [Nat.mul_le_mul_left (q.descFactorial (m+1)) threshold]
      _ ≤ _ := by simpa [pow_succ,mul_assoc] using fact
  have exactCount := cardinality (X:=X) m
  change Nat.card (Good X m)*q^m=q.descFactorial (m+1)*q^q at exactCount
  rw [Nat.card_eq_fintype_card (α:=X × (X → X)),Fintype.card_prod,Fintype.card_fun]
  change _ ≤ q*q^q
  apply Nat.le_of_mul_le_mul_right (c:=q^m) _ (pow_pos hq _)
  rw [mul_assoc 2,exactCount]
  calc
    _ = (2*q.descFactorial (m+1))*q^q := by ring
    _ ≤ q^(m+1)*q^q := Nat.mul_le_mul_right _ h
    _ = _ := by rw [pow_succ];ring

end Foundations.RandomMapOrbit
