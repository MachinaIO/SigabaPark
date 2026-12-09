import Definitions.Def_Foundations_CommittedPadMachines
import Definitions.Def_Foundations_ConversationNativeBound

/-! # Adaptive committed-circuit simulation against a native DDH base and pair

The DDH challenger supplies the base and a single pair. The terminal test
chooses the formula and witness independently of its input and applies the
protocol simulator to the resulting pads. Local real and random pad samplers
use one and two exponent draws respectively. -/
namespace Foundations.CommittedNativeReduction
open SigabaNeo Cslib Probability.PMF CommittedCircuit CommittedCircuitVector ConversationNativeBound
open TranscriptHybrid (draws)
variable {q n m : ℕ} [Fact q.Prime] {G V C S : Type} [Fintype G] [AddCommGroup G]
  [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V] [DecidableEq G] [DecidableEq V]
variable (g : G) (ι : C ↪ ZMod q) (first : PMF (First q n m V C S))
  (D : S → Transcript q n m G V → PMF Bool)

noncomputable def finish (v : G) (xs : List (G × G)) :=
  first.bind fun a => ComputationalViews.fromList m (fun w => ctx g ι D a (pack v w)) xs
noncomputable def bases := (uniformOfFintype (ZMod q)).map (fun a => a • g)

private theorem move {A B X : Type} (μ : PMF A) (ν : PMF B) (i : ℕ)
    (f : A → List B → PMF X) :
    μ.bind (fun a => draws ν i (f a)) = draws ν i (fun xs => μ.bind fun a => f a xs) := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih =>
    simp only [draws]
    rw [PMF.bind_comm]
    congr 1; funext v; exact ih (fun a vs => f a (v::vs))

private theorem interpose {A X : Type} (μ ν : PMF A) (i : ℕ) (f : List A → A → PMF X) :
    μ.bind (fun a => draws ν i (fun xs => f xs a)) = draws ν i (fun xs => μ.bind (f xs)) :=
  move μ ν i (fun a xs => f xs a)

theorem step (i : ℕ) (b : Bool) :
    ddh (q:=q) g b (reduction g ι first D i) =
    TranscriptHybrid.one (bases (q:=q) g) (realPair (q:=q) g) (fun _ => randomPair)
      (finish g ι first D) (fun v => if b then randomPair else realPair (q:=q) g v) i (m-(i+1)) := by
  unfold ddh reduction bases TranscriptHybrid.one
  rw [PMF.bind_map]
  congr 1; funext z
  dsimp only [Function.comp_apply]
  unfold CommittedCircuit.test finish
  simp_rw [move first (realPair (q:=q) g _) i]
  simp_rw [move first (randomPair (G:=G)) (m-(i+1))]
  exact interpose _ _ _ _

theorem adaptive (hg : Function.Bijective (fun a : ZMod q => a • g))
    (M : Components m (finish g ι first D)) (t : ℕ) (δ : ℝ)
    (hr : ∀ v,dist (M.real v) (realPair (q:=q) g v) ≤ ((2^t%q:ℕ):ℝ)/(2:ℝ)^t)
    (hs : ∀ v,dist (M.sim v) randomPair ≤ 2*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t))
    (hd : ∀ i,|(game M (bases (q:=q) g) (realPair (q:=q) g) i true).toReal -
      (game M (bases (q:=q) g) (fun _ => randomPair) i true).toReal| ≤ δ) :
    |(CommittedCircuit.adaptive g ι first D false true).toReal -
      (CommittedCircuit.adaptive g ι first D true true).toReal| ≤
      m*(δ+4*((m-1:ℕ)*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t))) := by
  apply adaptive_bound g ι hg first D
  intro i hi
  have e := ConversationNativeBound.hop M (bases (q:=q) g) (realPair (q:=q) g)
    (fun _ => randomPair) ⟨i,hi⟩ _ _ δ hr hs (hd _)
  simp only [TranscriptHybrid.advantage,Fin.val_mk] at e
  rw [step,step]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  apply e.trans
  have k : i+(m-(i+1))=m-1 := by omega
  have h : (i:ℝ)+((m-(i+1):ℕ):ℝ)=((m-1:ℕ):ℝ) := by exact_mod_cast k
  rw [←h]
  have hp : 0 ≤ (i:ℝ)*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t) := by positivity
  linarith

end Foundations.CommittedNativeReduction
