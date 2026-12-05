import Definitions.Def_Foundations_SigmaCompose
import CslibFrontier.Probability.Forking

/-! # Multiple impersonation with a public challenge vector

Boneh–Shoup v0.6, Lemmas 19.6, 19.8 and 19.17, pp. 764, 768 and 785.
Fixing private coins leaves a deterministic strategy. Each commitment can inspect
only the previous challenges; its final answer can inspect all of them. Forking
reruns this strategy on a vector with the same prefix and a fresh suffix. The
private coins may include the public-key-dependent simulated eavesdropping views.
-/
namespace Foundations.SigmaImpersonation
open Cslib Cslib.Probability SigmaCompose
variable {C X Y T Z S : Type} {r : ℕ}

structure Adversary (C Y T Z S : Type) (r : ℕ) where
  commit : S → Y → (j : Fin r) → (Fin j.val → C) → T
  finish : S → Y → (Fin r → C) → Bool × Fin r × Z

def priorChallenges (h : Fin r → C) (j : Fin r) (i : Fin j.val) : C := h ⟨i.val,i.isLt.trans j.isLt⟩

open Classical in
noncomputable def run (P : Protocol C X Y T Z) (A : Adversary C Y T Z S r)
    (key : Y × S) (h : Fin r → C) : Option (Fin r) × (Y × T × C × Z) :=
  let a := A.finish key.2 key.1 h
  let j := a.2.1
  let t := A.commit key.2 key.1 j (priorChallenges h j)
  (if a.1=true ∧ P.accept key.1 t (h j) a.2.2 then some j else none,(key.1,t,h j,a.2.2))

theorem successful (P : Protocol C X Y T Z) (A : Adversary C Y T Z S r)
    {key : Y × S} {h : Fin r → C} {j : Fin r} {out : Y × T × C × Z}
    (hr : run P A key h = (some j,out)) :
    out.1=key.1 ∧ out.2.1=A.commit key.2 key.1 j (priorChallenges h j) ∧
    out.2.2.1=h j ∧ P.accept out.1 out.2.1 out.2.2.1 out.2.2.2 := by
  classical
  unfold run at hr
  dsimp only at hr
  split at hr
  next ok =>
    obtain ⟨hj,ho⟩ := Prod.mk.inj hr
    obtain rfl := Option.some.inj hj
    subst out
    exact ⟨rfl,rfl,rfl,ok.2⟩
  next => simp at hr

variable (P : Protocol C X Y T Z) (A : Adversary C Y T Z S r)
variable [Fintype C] [Nonempty C] [DecidableEq C]
abbrev Output (Y T C Z : Type) := Y × T × C × Z

/-- Given the two saved transcripts, extract the witness associated with their public key. -/
def recover (o : Option (Fin r × Output Y T C Z × Output Y T C Z)) : Option (Y × X) :=
  o.map fun a =>
    let l := a.2.1
    let b := a.2.2
    (l.1,P.extract l.1 l.2.1 l.2.2.1 l.2.2.2 b.2.2.1 b.2.2.2)

theorem fork_valid (hs : P.Sound) (coins : PMF (Y × S))
    {j : Fin r} {a b : Output Y T C Z} (hf : some (j,a,b) ∈ (Forking.fork coins (run P A)).support) :
    P.rel (P.extract a.1 a.2.1 a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2) a.1 := by
  obtain ⟨k,_,h,h',hp,hn,ha,hb⟩ := Forking.mem_support_fork hf
  obtain ⟨hay,hat,hac,haa⟩ := successful P A ha
  obtain ⟨hby,hbt,hbc,hba⟩ := successful P A hb
  have eq : priorChallenges h j=priorChallenges h' j := funext fun i => hp _ i.isLt
  rw [← hay] at hby
  have et : b.2.1=a.2.1 := by rw [hat,hbt,eq]
  rw [hby,et] at hba
  exact hs _ _ _ _ _ _ (by rwa [hac,hbc]) haa hba

open Classical in
noncomputable def win (P : Protocol C X Y T Z) (o : Option (Y × X)) : Bool :=
  o.any fun a => decide (P.rel a.2 a.1)

theorem fork_game (hs : P.Sound) (coins : PMF (Y × S)) :
    ((Forking.fork coins (run P A)).map (recover (r:=r) P)).map (win P) =
    (Forking.fork coins (run P A)).map Option.isSome := by
  classical
  rw [PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  intro o ho
  cases o with
  | none => rfl
  | some a => exact decide_eq_true (fork_valid P A hs coins ho)

theorem tight (hs : P.Sound) (coins : PMF (Y × S)) :
    let ε := (Forking.accept coins (run P A) true).toReal
    let B := (Forking.fork coins (run P A)).map (recover (r:=r) P)
    ε^2 / r - ε / Fintype.card C ≤ (B.map (win P) true).toReal := by
  dsimp only
  rw [fork_game P A hs]
  exact Forking.sq_div_sub_le_fork coins (run P A)

end Foundations.SigmaImpersonation
