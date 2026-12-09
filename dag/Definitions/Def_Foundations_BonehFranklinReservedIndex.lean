import Definitions.Def_Foundations_BonehFranklinGuessClock

/-! # Reserving the DBDH exponent at a first-lookup index
The single private exponent is sampled before any adaptive lookup. Ordinary
misses get independent scalars. At the guessed first-lookup index the cache
stores a marker, so its answer is the reserved exponent. Forgetting the
private representation recovers the joint law of honest memoized lookups.
-/
namespace Foundations.BonehFranklin.ReservedIndex
open SigabaNeo Cslib ROM
abbrev CP := Pairing.Certified.Params
abbrev S (P : CP) := Fin P.val.q
abbrev Plain (P : CP) := List (Word × S P)
abbrev Hidden (P : CP) := S P × IndexedSimulator.Cache P

def marks (P : CP) (idx : ℕ) : Plain P → IndexedSimulator.Cache P
  | [] => []
  | (i,v)::xs => (i,if xs.length=idx then none else some v)::marks P idx xs

def special (P : CP) (idx : ℕ) : Plain P → Option (S P)
  | [] => none
  | (_,v)::xs => if xs.length=idx then some v else special P idx xs

noncomputable def pack (P : CP) (idx : ℕ) (xs : Plain P) : PMF (Hidden P) :=
  match special P idx xs with
  | some v => PMF.pure (v,marks P idx xs)
  | none => (BLSGroupROM.uniformScalar P).map (fun v => (v,marks P idx xs))

noncomputable def plain (P : CP) (i : Word) (s : Plain P) :=
  memoize (fun _ => BLSGroupROM.uniformScalar P) i s

noncomputable def hidden (P : CP) (idx : ℕ) (i : Word) (s : Hidden P) : PMF (S P × Hidden P) :=
  (IndexedSimulator.get P idx i {cache:=s.2}).map fun r => (r.1.getD s.1,s.1,r.2.cache)

private theorem len (P : CP) (idx : ℕ) (xs : Plain P) : (marks P idx xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons p l ih => cases p;simp [marks,ih]

private theorem early (P : CP) (idx : ℕ) (xs : Plain P) (h : xs.length ≤ idx) :
    special P idx xs=none := by
  induction xs with
  | nil => rfl
  | cons p l ih => cases p;simp only [List.length_cons] at h;simp [special,show l.length≠idx by omega,ih (by omega)]

private theorem lookup_none (P : CP) (idx : ℕ) (xs : Plain P) (i : Word) :
    (marks P idx xs).lookup i=none ↔ xs.lookup i=none := by
  induction xs with
  | nil => simp [marks]
  | cons p l ih =>
    cases p with
    | mk j v => cases e : i==j <;> simp [marks,List.lookup,e,ih]

private theorem resolve (P : CP) (idx : ℕ) (xs : Plain P) (β : S P)
    (valid : ∀ v, special P idx xs=some v → v=β) :
    (marks P idx xs).map (fun z => (z.1,z.2.getD β))=xs := by
  induction xs with
  | nil => rfl
  | cons p l ih =>
    cases p with
    | mk j v =>
      by_cases h : l.length=idx
      · have eq := valid v (by simp [special,h])
        have small := early P idx l h.le
        simp [marks,h,eq,ih (by simp [small])]
      · simp [marks,h,ih (by simpa [special,h] using valid)]

private theorem decoded_lookup (P : CP) (i : Word) (β : S P) (xs : IndexedSimulator.Cache P) :
    (xs.map (fun z => (z.1,z.2.getD β))).lookup i=(xs.lookup i).map (fun v => v.getD β) := by
  induction xs with
  | nil => rfl
  | cons p l ih =>
    cases p with
    | mk j v => cases e : i==j <;> simp [List.lookup,e,ih]

theorem step (P : CP) (idx : ℕ) (i : Word) (xs : Plain P) :
    (plain P i xs).bind (fun r => (pack P idx r.2).map (r.1,·)) =
      (pack P idx xs).bind (hidden P idx i) := by
  classical
  cases hit : xs.lookup i with
  | some v =>
    rw [plain,memoize_of_some _ _ _ _ hit,Probability.PMF.monad_pure_eq_pure,PMF.pure_bind,←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    rintro ⟨β,t⟩ ht
    have rep : t=marks P idx xs ∧ ∀ w, special P idx xs=some w → w=β := by
      cases hs : special P idx xs with
      | none =>
        simp [pack,hs] at ht
        exact ⟨ht.2.symm,by simp [hs]⟩
      | some w => simp [pack,hs] at ht;obtain ⟨rfl,rfl⟩ := ht;simp [hs]
    obtain ⟨rfl,valid⟩ := rep
    have d := decoded_lookup P i β (marks P idx xs)
    rw [resolve P idx xs β valid,hit] at d
    cases hm : (marks P idx xs).lookup i with
    | none => simp [hm] at d
    | some z =>
      have hv : z.getD β=v := by simpa [hm,eq_comm] using d
      simp [hidden,IndexedSimulator.get,hm,hv]
  | none =>
    have miss := (lookup_none P idx xs i).mpr hit
    rw [plain,memoize_of_none _ _ _ hit]
    simp only [Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,PMF.bind_bind,PMF.pure_bind]
    by_cases now : xs.length=idx
    · have tmp := early P idx xs now.le
      simp [pack,special,marks,now,tmp,hidden,IndexedSimulator.get,miss,len,PMF.bind_map,PMF.map_comp,PMF.map,Function.comp_def]
    · cases hs : special P idx xs with
      | some β =>
        simp [pack,special,marks,now,hs,hidden,IndexedSimulator.get,miss,len,PMF.map_comp,PMF.map,Function.comp_def]
      | none =>
        simp only [pack,special,marks,now,ite_false,hs,hidden,IndexedSimulator.get,miss,len,PMF.bind_map,
          PMF.map_comp,PMF.map,PMF.bind_bind,PMF.pure_bind,Function.comp_def,Option.getD_some]
        exact PMF.bind_comm .. 

theorem adaptive (P : CP) (idx : ℕ) {α : Type}
    (client : ProbOracleComp (fun _ : Word => S P) α) :
    (ProbOracleComp.runWith (plain P) client []).bind (fun r => (pack P idx r.2).map (r.1,·)) =
      (BLSGroupROM.uniformScalar P).bind fun β => ProbOracleComp.runWith (hidden P idx) client (β,[]) := by
  have law := ProbOracleComp.runWith_simulation (plain P) (hidden P idx) (pack P idx) (step P idx) client []
  exact law.trans (by simp [pack,special,marks,PMF.bind_map,Function.comp_def])

end Foundations.BonehFranklin.ReservedIndex
