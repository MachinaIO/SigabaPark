import Definitions.Def_Foundations_SigmaSelection
import CslibFrontier.Probability.Product

/-! # Embedding the external verifier in repeated impersonation
The wrapper sends the commitment at its guessed position before seeing the external
challenge. It simulates the remaining verifiers with private uniform coins and aborts
unless the adversary nominates the guessed position. -/
namespace Foundations.SigmaGuess
open Cslib SigmaCompose SigmaImpersonation SigmaSelection
variable {C X Y T Z S : Type} [Fintype C] [Nonempty C] {r : ℕ} [NeZero r]
variable (P : Protocol C X Y T Z) (A : Adversary C Y T Z S r)

open Classical in
noncomputable def attempt (k : Y × S) (j : Fin r) (h : Fin r → C) (c : C) : Bool :=
  let t := A.commit k.2 k.1 j (priorChallenges h j)
  let a := A.finish k.2 k.1 (Function.update h j c)
  a.1 && decide (j=a.2.1) && decide (P.accept k.1 t c a.2.2)

theorem hit (k : Y × S) (j : Fin r) (h : Fin r → C) (c : C) :
    attempt P A k j h c = test true j (run P A k (Function.update h j c)).1 := by
  classical
  have hp : priorChallenges (Function.update h j c) j = priorChallenges h j := by
    funext i
    apply Function.update_of_ne
    exact fun eq => (Nat.ne_of_lt i.isLt) (congrArg Fin.val eq)
  unfold attempt run
  dsimp only
  generalize A.finish k.2 k.1 (Function.update h j c)=a
  rcases a with ⟨b,i,z⟩
  by_cases hi : j=i
  · subst i
    simp [Function.update_self,hp,test]
    split <;> simp_all
  · simp [hi,test]
    split <;> simp_all

noncomputable def single (coins : PMF (Y × S)) : PMF Bool :=
  (Probability.PMF.uniformOfFintype (Fin r)).bind fun j => coins.bind fun k =>
    (Probability.PMF.uniformOfFintype (Fin r → C)).bind fun h =>
      (Probability.PMF.uniformOfFintype C).map (attempt P A k j h)

noncomputable def nominated (coins : PMF (Y × S)) : PMF (Option (Fin r)) :=
  coins.bind fun k => (Probability.PMF.uniformOfFintype (Fin r → C)).map fun h => (run P A k h).1

theorem distribution (coins : PMF (Y × S)) :
    single P A coins = trial (fun _ => nominated P A coins) id true := by
  unfold single trial nominated
  congr 1
  funext j
  rw [PMF.map_bind]
  congr 1
  funext k
  simp only [PMF.map_comp,Function.comp_def,← PMF.bind_pure_comp]
  rw [PMF.bind_comm]
  simp only [PMF.bind_bind,PMF.pure_bind]
  rw [Probability.PMF.bind_uniformOfFintype_update j (fun h => PMF.pure (test true j (id (run P A k h).1)))]
  simp only [hit,id_eq]

theorem reduction (coins : PMF (Y × S)) :
    single P A coins true = ((nominated P A coins).map Option.isSome true)/r := by
  rw [distribution]
  simpa using guess (nominated P A coins) id (0 : Fin r)
end Foundations.SigmaGuess
