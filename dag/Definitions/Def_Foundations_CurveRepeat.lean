import Definitions.Def_Foundations_CurveCase
import Definitions.Def_Foundations_MachineLoop

/-! # Re-enter a deterministic fixed-width state update
The round machine is stored once. The existing MLoop clock and description
bound applies to every iteration count, including zero.
-/
namespace Foundations.CurveRepeat
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open ShamirRoot RSAHashStages RSAHashWires
abbrev Word := List Bool
noncomputable def keep (L : ℕ) := route [L] .input
noncomputable def unwrap (L : ℕ) := route [L] (.reg 0)
noncomputable def repeatStage (S : Stage) (L K : ℕ) : Stage :=
  let R := (keep L).M
  let Q := (unwrap L).M
  let N := 2*L+1
  ⟨MLoop.loopMachine S.M R Q N K,MLoop.loopC R Q N K*S.bound^6,
    (MLoop.cost_loopMachine_le_pow ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left S.cost 6))⟩
def advance {α : Type} (f : α→α) : ℕ → α → α
  | 0,a => a
  | k+1,a => advance f k (f a)

theorem run_repeat {α : Type} (S : Stage) (L K : ℕ) (enc : α → Word) (f : α → α)
    (hl : ∀ a,(enc a).length=L) (hs : ∀ a,S.M.run (enc a)=PMF.pure (enc (f a))) (a : α) :
    (repeatStage S L K).M.run (encodeTuple [enc a]) = PMF.pure (enc (advance f K a)) := by
  let wrap := fun x : Word => encodeTuple [x]
  let step := fun x : Word => (S.M.run (StreamCipher.dec1 x)).map wrap
  let Inv := fun (_ : ℕ) (x : Word) => ∃ a, x=wrap (enc a)
  have st (v : α) : step (wrap (enc v))=PMF.pure (wrap (enc (f v))) := by
    simp only [step,wrap,encodeTuple_single,ElGamalM.dec1_frame,hs,PMF.pure_map]
  have hr (j : ℕ) (x : Word) (hx : Inv (j+1) x) : ∃ u rest,x=MultiTapeTM.frame u++rest ∧
      ((S.M.run u).bind fun w => (keep L).M.run (MultiTapeTM.frame w++rest))=step x := by
    obtain ⟨v,rfl⟩ := hx
    refine ⟨enc v,[],by simp [wrap,encodeTuple_single],?_⟩
    rw [hs,PMF.pure_bind,List.append_nil,st]
    change (keep L).M.run (MultiTapeTM.frame (enc (f v)))=_
    rw [←encodeTuple_single]
    exact route_run _ .input _ (by simp [hl])
  have hi (j : ℕ) (x : Word) (hx : Inv (j+1) x) (z : Word) (hz : z∈(step x).support) : Inv j z := by
    obtain ⟨v,rfl⟩ := hx
    rw [st,PMF.support_pure,Set.mem_singleton_iff] at hz
    exact ⟨f v,hz⟩
  have iter (k : ℕ) (v : α) : Iterate.kpow step k (wrap (enc v))=PMF.pure (wrap (enc (advance f k v))) := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih => change (step (wrap (enc v))).bind _ = _; rw [st,PMF.pure_bind];exact ih (f v)
  rw [repeatStage,MLoop.run_loopMachine step Inv hr hi (2*L+1) K _ (show Inv K (wrap (enc a)) from ⟨a,rfl⟩)
    (by simp [wrap,encodeTuple_cons,encodeTuple_nil,hl])]
  change (Iterate.kpow step K (wrap (enc a))).bind _=_
  rw [iter,PMF.pure_bind]
  exact (route_run _ (.reg 0) _ (by simp [hl] : ([enc (advance f K a)].map List.length)=[L])).trans (by rfl)
end Foundations.CurveRepeat
