import Definitions.Def_Foundations_ROM
import Definitions.Def_Foundations_Winternitz_ReductionOne

/-! # Preimage sampling for full-domain hash in the random-oracle model

Boneh–Shoup v0.6, Theorem 13.3, pp. 534–535. At a fixed key the hash ranges over
all words of a specified length. Channel zero signs an admitted message and channel one
evaluates the shared public hash. The simulator caches uniform preimages, so a signature
requires only a table lookup and a hash reply requires one public forward evaluation.
The representation theorem preserves both query logs as well as the entire visible table.
This is the distributional step before embedding an inversion challenge. -/

namespace Foundations.FDHROM
open SigabaNeo Cslib ROM

def visible (f : Word → Word) (s : State) : State :=
  {s with table := s.table.map (fun e => (e.1, f e.2))}

theorem lookup_visible (f : Word → Word) (t : Table) (m : Word) :
    (t.map (fun e => (e.1,f e.2))).lookup m = (t.lookup m).map f := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨k,v⟩
    cases hm : m == k <;> simp [List.lookup,hm,ih]

def isPublic (q : Fin 2 × Word) := decide (q.1 = 1)

noncomputable def real (h : ROM.Params) (allowed : Word → Bool) (inv : Word → Word)
    (q : Fin 2 × Word) : Game Word := fun s =>
  if isPublic q then hash h true q.2 s
  else if allowed q.2 && decide (q.2.length ≤ h.maxInput) then
    (hash h false q.2 s).map (Prod.map inv id)
  else PMF.pure ([],s)

noncomputable def simulated (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (q : Fin 2 × Word) : Game Word := fun s =>
  if isPublic q then
    (hash h true q.2 s).map (Prod.map (fun x => if q.2.length ≤ h.maxInput then f x else []) id)
  else if allowed q.2 && decide (q.2.length ≤ h.maxInput) then hash h false q.2 s
  else PMF.pure ([],s)

theorem oneStep (h : ROM.Params) (allowed : Word → Bool) (f inv : Word → Word)
    (law : (uniformWord h.outLen).map f = uniformWord h.outLen)
    (inverse : Function.LeftInverse inv f) (q : Fin 2 × Word) (s : State) :
    (simulated h allowed f q s).map (Prod.map id (visible f)) =
      real h allowed inv q (visible f s) := by
  have hv : (visible f s).table.lookup q.2 = (s.table.lookup q.2).map f :=
    lookup_visible ..
  by_cases len : q.2.length ≤ h.maxInput
  · cases ht : s.table.lookup q.2 with
    | none =>
      simp only [ht,Option.map_none] at hv
      have H (b : Bool) := hash_fresh h b q.2 s len ht
      have V (b : Bool) := hash_fresh h b q.2 (visible f s) len hv
      have changeVars {α : Type} (g : Word → α) :
          (uniformWord h.outLen).map g = (uniformWord h.outLen).map (g ∘ f) := by
        conv_lhs => rw [←law,PMF.map_comp]
      by_cases hp : isPublic q <;> by_cases ha : allowed q.2 <;>
        simp [simulated,real,hp,ha,len,H,V,PMF.map_comp]
      all_goals
        conv_rhs => rw [changeVars]
        apply congrArg (fun g => (uniformWord h.outLen).map g)
        funext x
        simp [Function.comp_def,visible,record,program,inverse x]
    | some x =>
      simp only [ht,Option.map_some] at hv
      have H (b : Bool) := hash_hit h b q.2 x s len ht
      have V (b : Bool) := hash_hit h b q.2 (f x) (visible f s) len hv
      by_cases hp : isPublic q <;> by_cases ha : allowed q.2 <;>
        simp [simulated,real,hp,ha,len,H,V,inverse x] <;> rfl
  · by_cases hp : isPublic q <;> simp [simulated,real,hp,len,ROM.hash,visible,record]

end Foundations.FDHROM
