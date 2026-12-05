import Definitions.Def_Foundations_SigmaMachineRewind
import CslibFrontier.Probability.Conditioning

/-! # Rewinding from the challenge recorded in the output
Disintegrating the actual tape continuation by its decoded challenge gives
the answer kernel. No independently specified answer distribution is needed. -/
namespace Foundations.SigmaLabeledRewind
open SigabaNeo Cslib Turing MultiTapeMachine SigmaMachineRewind Probability.PMF
variable {C : Type} (tag : W → C)
noncomputable def joint (D : PMF W) := D.map (fun w => (tag w,w))
theorem tags (D : PMF W) : (joint tag D).map Prod.fst=D.map tag := by rw [joint,PMF.map_comp];rfl
theorem disintegrate (D : PMF W) :
    D=(D.map tag).bind (conditionalSnd (joint tag D)) := by
  have eq := congrArg (fun (μ : PMF (C × W)) => μ.map Prod.snd) (bind_conditionalSnd (joint tag D))
  have ident (μ : PMF W) : μ.map (fun x => x)=μ := PMF.map_id μ
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,ident,joint] at eq
  exact eq.symm

theorem fiber (D : PMF W) (c : C) (hc : c∈(D.map tag).support) (w : W)
    (hw : w∈(conditionalSnd (joint tag D) c).support) : w∈D.support ∧ tag w=c := by
  rw [←tags tag D] at hc
  rw [mem_support_conditionalSnd_iff _ _ hc,joint,PMF.mem_support_map_iff] at hw
  obtain ⟨v,hv,eq⟩ := hw
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨hv,rfl⟩

theorem reduction [Finite C] [DecidableEq C] {k n : ℕ} (N : MultiTapePTM k Bool (Fin n))
    (stop : Fin n → Bool) (T : ℕ) (x : W) (F : Machine) (ok witness : W → Bool) (κ : ℝ)
    (atom : ∀ s∈(first N stop T x).support,∀ c,((rest N x s).map tag c).toReal ≤ κ)
    (sound : ∀ s∈(first N stop T x).support,∀ a∈(rest N x s).support,∀ b∈(rest N x s).support,
      ok a=true → ok b=true → tag a≠tag b → ((F.run (encodeTuple [a,b])).map witness) true=1) :
    let ε := (((Machine.ofPTM N T).run x).map ok true).toReal
    ε^2-κ*ε ≤ (((attack N stop T F).run x).map witness true).toReal := by
  apply security N stop T x F ok witness (fun s => (rest N x s).map tag)
    (fun s => conditionalSnd (joint tag (rest N x s))) κ atom (fun s _ => disintegrate tag _)
  intro s hs c hc d hd a ha b hb oa ob ne
  obtain ⟨h1,h2⟩ := fiber tag _ c hc a ha
  obtain ⟨h3,h4⟩ := fiber tag _ d hd b hb
  exact sound s hs a h1 b h3 oa ob (by rwa [h2,h4])
end Foundations.SigmaLabeledRewind
