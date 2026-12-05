import Definitions.Def_Foundations_PRFOutputBlocks
import CslibFrontier.Probability.PMF.Uniform

/-! # HKDF-Expand with feedback and a one-octet block counter (§8.10.5)
The first query has no previous block. Every subsequent query includes the
whole preceding output. Counter-separated rows of a random function are
independent even when the input within each row is chosen adaptively.
-/
namespace Foundations.HKDFChain
open Cslib Cslib.Probability
variable {Y : Type} [Fintype Y] [Nonempty Y] [DecidableEq Y]
abbrev Row (Y : Type) := Option Y → Y

def chain : (n : ℕ) → (Fin n → Row Y) → Option Y → (Fin n → Y)
  | 0,_,_ => Fin.elim0
  | n+1,F,prev =>
    let y := F 0 prev
    Fin.cons y (chain n (fun j => F j.succ) (some y))

private theorem uniform_cons (Z : Type) [Fintype Z] [Nonempty Z] (n : ℕ) :
    PMF.uniformOfFintype (Fin (n+1) → Z) =
      (PMF.uniformOfFintype Z).bind fun z => (PMF.uniformOfFintype (Fin n → Z)).map (Fin.cons z) := by
  rw [← PMF.uniformOfFintype_map_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Z)),
    ← PMF.uniformOfFintype_prod,PMF.map_bind]
  congr 1; funext z
  rw [PMF.map_comp]; rfl

private theorem uniform_eval (x : Option Y) :
    (PMF.uniformOfFintype (Row Y)).map (fun f => f x) = PMF.uniformOfFintype Y := by
  classical
  let e := Equiv.piSplitAt x (fun _ : Option Y => Y)
  calc _ = ((PMF.uniformOfFintype (Row Y)).map e).map Prod.fst := by rw [PMF.map_comp]; rfl
       _ = _ := by rw [PMF.uniformOfFintype_map_equiv]; exact PMF.uniformOfFintype_prod_map_fst

theorem chain_uniform (n : ℕ) (prev : Option Y) :
    (PMF.uniformOfFintype (Fin n → Row Y)).map (fun F => chain n F prev) =
      PMF.uniformOfFintype (Fin n → Y) := by
  induction n generalizing prev with
  | zero =>
    let e := Equiv.ofUnique (Fin 0 → Row Y) (Fin 0 → Y)
    have he : (fun F => chain 0 F prev) = e := funext fun _ => Subsingleton.elim _ _
    rw [he,PMF.uniformOfFintype_map_equiv]
  | succ n ih =>
    rw [uniform_cons (Row Y),PMF.map_bind,uniform_cons Y n]
    conv_rhs => rw [← uniform_eval prev,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext f
    simp only [Function.comp_apply]
    rw [PMF.map_comp,← ih (some (f prev)),PMF.map_comp]
    rfl

abbrev Octet := Fin 256

def wire {q d : ℕ} (hq : q ≤ 255) (info : List Octet) (i : Fin q) (z : Option (Fin d → Octet)) :=
  (z.elim [] List.ofFn ++ info) ++ [show Octet from ⟨i.val+1,by omega⟩]

theorem wire_injective {q d : ℕ} (hq : q ≤ 255) (hd : 0 < d) (info : List Octet) :
    Function.Injective (fun p : Fin q × Option (Fin d → Octet) => wire hq info p.1 p.2) := by
  rintro ⟨i,z⟩ ⟨j,w⟩ h
  simp only [wire,List.append_inj_left'] at h
  have hi : i=j := by
    have e := congrArg List.getLast? h
    simp [wire] at e
    exact Fin.ext (by omega)
  subst j
  have he : z.elim [] List.ofFn = w.elim [] List.ofFn :=
    List.append_cancel_right (List.append_cancel_right h)
  congr 1
  cases z <;> cases w <;> simp_all [Option.elim,List.ofFn_inj]
  all_goals first | contradiction | (exfalso; have ht := congrArg List.length he; simp at ht; omega)

end Foundations.HKDFChain
