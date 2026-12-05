import Definitions.Def_Foundations_ThresholdGapGames
import Definitions.Def_Foundations_PKE_OneCCAtoCCA
import Definitions.Def_Foundations_CPACipher
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-! Single left/right embedding for adaptive Game 22.11. The pivot counts
all oracle accesses, so its bound is the physical adversary clock. All
nonpivot admissible encryptions request two equal messages. The host keeps
the original corrupted-key view, AD set and per-AD decryption budgets. -/
namespace Foundations.ThresholdGapPivot
open SigabaNeo Cslib ThresholdGapGames Threshold
abbrev Query := Fin 3 × Word
abbrev Extended := ℕ × State

noncomputable def mask (p : ThresholdDec.Params) (right : Bool) (u : Query) : Query := by
  classical
  exact if u.1=ThresholdDec.encOp then
    match decodeArgs 3 u.2 with
    | some [m,n,d] => if ThresholdDec.IsMsg p m ∧ ThresholdDec.IsMsg p n ∧ m.length=n.length ∧ ThresholdDec.IsAD p d then
        let a := if right then n else m
        (u.1,encodeTuple [a,a,d])
      else u
    | _ => u
  else u

open Classical in
noncomputable def scopedOracle (scope : Word → Word → Word) (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (b : Bool) :
    Fin 3 × Word → StateT State PMF Word := fun q s =>
  if q.1=ThresholdDec.setupOp then setup p.n p.t (ThresholdDec.keyGen p f) q.2 s else
  if q.1=ThresholdDec.encOp then
    match s.keys,decodeArgs 3 q.2 with
    | some k,some [m₀,m₁,d] =>
      if ThresholdDec.IsMsg p m₀ ∧ ThresholdDec.IsMsg p m₁ ∧ m₀.length=m₁.length ∧ ThresholdDec.IsAD p d then
        (ThresholdDec.enc p f k.1 (if b then m₁ else m₀) d).map fun c =>
          (c,{s with challenged := insert (scope c d) s.challenged})
      else PMF.pure ([],s)
    | _,_ => PMF.pure ([],s)
  else
    match s.keys,decodeArgs 3 q.2 with
    | some k,some [c,d,j] =>
      if ThresholdDec.IsAD p d ∧ honest p.n s j ∧ allowed s p.t (scope c d) j.length then
        (ThresholdDec.dec p f (share p.n k.2.2 j.length) c d).map fun z => (z,next s (scope c d) j.length)
      else PMF.pure ([],s)
    | _,_ => PMF.pure ([],s)

variable (scope : Word → Word → Word)

theorem mask_law (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (r b : Bool) (u : Query) (s : State) :
    scopedOracle scope p f b (mask p r u) s=scopedOracle scope p f r u s := by
  classical
  have dec (a d : Word) : decodeArgs 3 (encodeTuple [a,a,d])=some [a,a,d] := CPACipher.decodeArgs_encodeTuple [a,a,d]
  rcases u with ⟨o,w⟩
  by_cases op : o=ThresholdDec.encOp
  · subst o
    cases hd : decodeArgs 3 w with
    | none => cases hk : s.keys <;> simp [mask,scopedOracle,hk,hd,ThresholdDec.encOp,ThresholdDec.setupOp]
    | some xs =>
      rcases xs with _|⟨m,_|⟨n,_|⟨d,_|⟨e,es⟩⟩⟩⟩ <;>
        cases hk : s.keys <;> simp [mask,scopedOracle,hk,hd,ThresholdDec.encOp,ThresholdDec.setupOp]
      all_goals
        by_cases good : ThresholdDec.IsMsg p m ∧ ThresholdDec.IsMsg p n ∧ m.length=n.length ∧ ThresholdDec.IsAD p d
        all_goals simp only [good,if_false,if_true] <;> cases r <;> cases b <;> simp_all [dec,CPACipher.decodeArgs_encodeTuple,ThresholdDec.encOp,ThresholdDec.setupOp]
  · simp [mask,op,scopedOracle]

noncomputable def counted (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (side : ℕ → Bool)
    (u : Query) (s : Extended) : PMF (Word × Extended) :=
  (scopedOracle scope p f (side s.1) u s.2).map fun z => (z.1,s.1+1,z.2)
noncomputable def pivot (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (j : ℕ) (b : Bool)
    (u : Query) (s : Extended) : PMF (Word × Extended) :=
  (scopedOracle scope p f b (if s.1=j then u else mask p (decide (s.1<j)) u) s.2).map fun z => (z.1,s.1+1,z.2)
noncomputable def value (p : ThresholdDec.Params) (A : Machine 3) (O : Query → StateT Extended PMF Word) :=
  outputsOne (A.runWith O (ThresholdDec.paramsWord p) (0,{}))

theorem adjacent (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (j : ℕ) (b : Bool) :
    pivot scope p f j b=counted scope p f (fun n => decide (n<j+b.toNat)) := by
  funext u s
  unfold pivot counted
  by_cases h : s.1=j
  · cases b <;> simp [h]
  · rw [if_neg h,mask_law]
    have eq : (s.1<j) ↔ s.1<j+b.toNat := by cases b <;> simp <;> omega
    simp [eq]

theorem original (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (A : Machine 3) (b : Bool) :
    value p A (counted scope p f (fun _ => b)) =
      outputsOne (A.runWith (scopedOracle scope p f b) (ThresholdDec.paramsWord p) {}) := by
  let O := counted scope p f (fun _ => b)
  have step (u : Query) (s : Extended) :
      (O u s).map (fun z => (z.1,z.2.2))=scopedOracle scope p f b u s.2 := by
    simp only [O,counted,PMF.map_comp,Function.comp_def];exact PMF.map_id _
  have h := ProbOracleComp.runWith_map_state O (scopedOracle scope p f b) Prod.snd step
    (A.machine.runOracle A.time (ThresholdDec.paramsWord p)) ((0,{}):Extended)
  unfold value outputsOne prob
  rw [show A.runWith (scopedOracle scope p f b) (ThresholdDec.paramsWord p) {} = _ from h.symm,PMF.toOuterMeasure_map_apply]
  rfl

theorem top (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (A : Machine 3) :
    value p A (counted scope p f (fun n => decide (n<A.time)))=value p A (counted scope p f (fun _ => true)) := by
  apply congrArg outputsOne
  have hb := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time (ThresholdDec.paramsWord p)).1
  apply PKE.runWith_congr_budget _ _ Prod.fst A.time _ _
    (hb.of_le (fun q => by rcases q with _|_ <;> simp)) _ (by simp)
  · intro u s h; simp [counted,h]
  · intro u s y hy
    obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact le_rfl

theorem loss (p : ThresholdDec.Params) (f : Impl ThresholdDec.sig) (A : Machine 3) :
    |outputsOne (A.runWith (scopedOracle scope p f false) (ThresholdDec.paramsWord p) {})-
      outputsOne (A.runWith (scopedOracle scope p f true) (ThresholdDec.paramsWord p) {})| ≤
      ∑ j ∈ Finset.range A.time, |value p A (pivot scope p f j false)-value p A (pivot scope p f j true)| := by
  let H := fun j => value p A (counted scope p f (fun n => decide (n<j)))
  have z : H 0 = outputsOne (A.runWith (scopedOracle scope p f false) (ThresholdDec.paramsWord p) {}) := by
    simpa [H] using original scope p f A false
  have t : H A.time = outputsOne (A.runWith (scopedOracle scope p f true) (ThresholdDec.paramsWord p) {}) :=
    (top scope p f A).trans (original scope p f A true)
  rw [←z,←t,←Finset.sum_range_sub' H]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  simp [H,adjacent]

end Foundations.ThresholdGapPivot
