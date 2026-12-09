import Definitions.Def_Foundations_AKEHSMPrequery

/-! # One HSM or encryption operation with a private continuation
The prelude may sample session keys and check certificates. The encryption
continuation retains those keys and the ciphertext for the next protocol
state. Instrumentation changes only the private prediction set and flag.
-/
namespace Foundations.AKEHSMInstruction
open SigabaNeo Cslib AKEPartner AKEHSMPrequery

inductive Cmd (α : Type) where
  | plain (law : PMF α)
  | hsm (msg : W) (law : PMF α)
  | crypt (pk m : W) (next : W → PMF α)

noncomputable def eval {α : Type} (p : PKE.Params) (I : Impl PKE.sig) : Cmd α → PMF α
  | .plain D | .hsm _ D => D
  | .crypt pk m k => (PKE.enc p I pk m).bind k

noncomputable def follow {α β : Type} (f : α → PMF β) : Cmd α → Cmd β
  | .plain D => .plain (D.bind f)
  | .hsm w D => .hsm w (D.bind f)
  | .crypt pk m k => .crypt pk m (fun c => (k c).bind f)

theorem seq {α β : Type} (p : PKE.Params) (I : Impl PKE.sig) (f : α → PMF β) (u : Cmd α) :
    eval p I (follow f u)=(eval p I u).bind f := by cases u <;> simp [eval,follow,PMF.bind_bind]

structure Log where
  seen : Finset W := ∅
  bad : Bool := false

noncomputable def next (four : Bool) (error : W) (l : Log) : Option W → Option W → Log
  | some msg,_ => {l with seen:=(predicted four msg).elim l.seen (fun c => insert c l.seen)}
  | none,some c => ⟨insert c l.seen,l.bad || decide (c≠error ∧ c∈l.seen)⟩
  | none,none => l

noncomputable def watched {α : Type} (p : PKE.Params) (I : Impl PKE.sig) (four : Bool) (error : W)
    (l : Log) : Cmd α → PMF (α × Log)
  | .plain D => D.map fun a => (a,l)
  | .hsm msg D => D.map fun a => (a,next four error l (some msg) none)
  | .crypt pk m k => (PKE.enc p I pk m).bind fun c => (k c).map fun a => (a,next four error l none (some c))

theorem erase {α : Type} (p : PKE.Params) (I : Impl PKE.sig) (four : Bool) (error : W) (l : Log)
    (u : Cmd α) : (watched p I four error l u).map Prod.fst=eval p I u := by
  cases u <;> simp [watched,eval,PMF.map_comp,PMF.map_bind,Function.comp_def,show (fun x : α => x)=id from rfl,PMF.map_id]

theorem growth {α : Type} (p : PKE.Params) (I : Impl PKE.sig) (four : Bool) (error : W) (l : Log)
    (u : Cmd α) (r : α × Log) (hr : r∈(watched p I four error l u).support) :
    r.2.seen.card≤l.seen.card+1 := by
  cases u with
  | plain D =>
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact Nat.le_succ _
  | hsm w D =>
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    cases h : predicted four w <;> simp [next,h,Finset.card_insert_le]
  | crypt pk m k =>
    obtain ⟨_,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact Finset.card_insert_le ..

theorem risk {α : Type} (p : PKE.Params) (I : Impl PKE.sig) (four : Bool) (error : W) (ε : ENNReal)
    (strong : Strong p I error ε) (l : Log) (clean : l.bad=false) (u : Cmd α) :
    (watched p I four error l u).toOuterMeasure {r | r.2.bad=true}≤l.seen.card*ε := by
  cases u with
  | plain D => simp [watched,PMF.toOuterMeasure_map_apply,Set.preimage,clean]
  | hsm msg D => simp [watched,next,PMF.toOuterMeasure_map_apply,Set.preimage,clean]
  | crypt pk m k =>
    let S := {c : W | c≠error ∧ c∈l.seen}
    have cover : S⊆⋃ c∈l.seen.erase error,({c}:Set W) := by
      intro c h
      exact Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr ⟨Finset.mem_erase.mpr h,rfl⟩⟩
    have mass : (PKE.enc p I pk m).toOuterMeasure S ≤ l.seen.card*ε := calc
      _ ≤ _ := (PKE.enc p I pk m).toOuterMeasure.mono cover
      _ ≤ ∑ c∈l.seen.erase error,(PKE.enc p I pk m).toOuterMeasure {c} := MeasureTheory.measure_biUnion_finset_le (μ:=(PKE.enc p I pk m).toOuterMeasure) _ _
      _ ≤ ∑ _c∈l.seen.erase error,ε := Finset.sum_le_sum (fun c hc => by
        rw [PMF.toOuterMeasure_apply_singleton];exact strong pk m c (Finset.mem_erase.mp hc).1)
      _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul];gcongr;exact Finset.erase_subset ..
    apply le_of_eq_of_le _ mass
    rw [watched,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_apply]
    apply tsum_congr
    intro c
    by_cases h : c≠error ∧ c∈l.seen <;>
      simp [S,next,PMF.toOuterMeasure_map_apply,Set.preimage,clean,h,Set.indicator,
        (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)]

end Foundations.AKEHSMInstruction
