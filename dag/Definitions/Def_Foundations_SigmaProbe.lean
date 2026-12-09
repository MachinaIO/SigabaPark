import Definitions.Def_Foundations_SigmaCompose

/-! # Concurrent probes of typed prover strategies
Boneh–Shoup v0.6, Theorem 19.21, p. 791. Preallocate n independent sessions.
With the other sessions and verifier coins fixed, a verifier sees a session's
commitment, chooses one challenge, and can subsequently use that response.
Unused sessions are covered by a constant continuation.
-/
namespace Foundations.SigmaProbe
open Cslib SigmaCompose
abbrev Session (C T Z : Type) := T × (C → Z)
variable {C X Y T Z R S : Type}
def Legal (D : List (Session C T Z) → PMF S) := ∀ l r : List (Session C T Z),
  ∃ (c : T → C) (finish : T × Z → PMF S), ∀ t a, D (l ++ (t,a)::r)=finish (t,a (c t))

noncomputable def bank (μ : PMF (Session C T Z)) : ℕ → PMF (List (Session C T Z))
  | 0 => PMF.pure []
  | n+1 => μ.bind fun v => (bank μ n).map (v::·)

theorem adaptive (μ ν : PMF (Session C T Z))
    (h : ∀ c,μ.map (fun v => (v.1,v.2 c)) = ν.map (fun v => (v.1,v.2 c))) (f : T → C) :
    μ.map (fun v => (v.1,v.2 (f v.1))) = ν.map (fun v => (v.1,v.2 (f v.1))) := by
  classical
  ext ⟨t,z⟩
  have diag (p : PMF (Session C T Z)) :
      p.map (fun v => (v.1,v.2 (f v.1))) (t,z)=p.map (fun v => (v.1,v.2 (f t))) (t,z) := by
    simp only [PMF.map_apply]
    apply tsum_congr
    intro v
    by_cases ht : v.1=t
    · simp [ht]
    · simp [ht,Ne.symm ht]
  rw [diag μ,diag ν,h]

theorem replace (μ ν : PMF (Session C T Z))
    (h : ∀ c,μ.map (fun v => (v.1,v.2 c)) = ν.map (fun v => (v.1,v.2 c))) (n : ℕ)
    (D : List (Session C T Z) → PMF S) (leg : Legal D) :
    (bank μ n).bind D = (bank ν n).bind D := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih =>
    simp only [bank,PMF.bind_bind,PMF.bind_map,Function.comp_def]
    calc
      _ = μ.bind fun v => (bank ν n).bind (fun r => D (v::r)) := by
        congr 1
        funext v
        apply ih
        exact fun l r => leg (v::l) r
      _ = _ := by
        rw [PMF.bind_comm μ, PMF.bind_comm ν]
        congr 1
        funext r
        obtain ⟨c,finish,law⟩ := leg [] r
        have e : (fun v : Session C T Z => D (v::r)) = fun v => finish (v.1,v.2 (c v.1)) :=
          funext fun v => law v.1 v.2
        rw [e]
        simpa only [PMF.bind_map,Function.comp_def] using
          congrArg (fun p : PMF (T × Z) => p.bind finish) (adaptive μ ν h c)

noncomputable def output (P : Protocol C X Y T Z) (n : ℕ) (rng : Y → PMF R)
    (D : Y → R → List (Session C T Z) → PMF S) (w : X) (y : Y) :=
  (rng y).bind fun s => (bank (P.prover w y) n).bind (D y s)

theorem independent (P : Protocol C X Y T Z) (hv : P.HVZK) (n : ℕ) (rng : Y → PMF R)
    (D : Y → R → List (Session C T Z) → PMF S) (leg : ∀ y s,Legal (D y s))
    (w w' : X) (y : Y) (hw : P.rel w y) (hw' : P.rel w' y) :
    output P n rng D w y = output P n rng D w' y := by
  unfold output
  congr 1
  funext s
  exact replace _ _ (fun c => (hv.2 w y hw c).symm.trans (hv.2 w' y hw' c)) n _ (leg y s)
end Foundations.SigmaProbe
