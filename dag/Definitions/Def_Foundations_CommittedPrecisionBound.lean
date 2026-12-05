import Definitions.Def_Foundations_CommittedNativeReduction

/-! # Finite-precision terminal simulation in the adaptive DDH hybrid

The ideal inner Sigma simulator draws a whole response vector. Its error
enters once per DDH experiment in addition to the local pad-pair costs. -/
namespace Foundations.CommittedNativeReduction
open SigabaNeo Cslib Probability.PMF CommittedCircuit ConversationNativeBound
variable {q n m : ℕ} [Fact q.Prime] {G V C S : Type} [Fintype G] [AddCommGroup G]
  [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V] [DecidableEq G] [DecidableEq V]
variable (g : G) (ι : C ↪ ZMod q) (first : PMF (First q n m V C S))
  (D : S → Transcript q n m G V → PMF Bool)

theorem native_bound (hg : Function.Bijective (fun a : ZMod q => a • g))
    (actual : G → List (G × G) → PMF Bool) (M : Components m actual) (t L : ℕ) (δ : ℝ)
    (hr : ∀ v,dist (M.real v) (realPair (q:=q) g v) ≤ ((2^t%q:ℕ):ℝ)/(2:ℝ)^t)
    (hs : ∀ v,dist (M.sim v) randomPair ≤ 2*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t))
    (ht : ∀ v xs, dist (actual v xs) (finish g ι first D v xs) ≤ L*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t))
    (hd : ∀ i,|(game M (bases (q:=q) g) (realPair (q:=q) g) i true).toReal -
      (game M (bases (q:=q) g) (fun _ => randomPair) i true).toReal| ≤ δ) :
    |(CommittedCircuit.adaptive g ι first D false true).toReal -
      (CommittedCircuit.adaptive g ι first D true true).toReal| ≤
      m*(δ+2*((2*(m-1)+L:ℕ)*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t))) := by
  let ε := (((2^t%q:ℕ):ℝ)/(2:ℝ)^t)
  have ep : 0 ≤ ε := by dsimp [ε];positivity
  apply adaptive_bound g ι hg first D
  intro i hi
  let j := m-(i+1)
  let idR := realPair (q:=q) g
  let idS := fun _ : G => randomPair (G:=G)
  let key := bases (q:=q) g
  let F := finish g ι first D
  have cmp (O : G → PMF (G × G)) : dist (TranscriptHybrid.one key M.real M.sim actual O i j)
        (TranscriptHybrid.one key idR idS F O i j) ≤ i*ε+(j*(2*ε)+L*ε) := by
    apply ConversationHybridError.mix
    intro v
    apply ConversationHybridError.block _ _ _ _ _ _ _ (hr v)
    intro xs
    apply ConversationHybridError.mix
    intro w
    apply ConversationHybridError.block _ _ _ _ _ _ _ (hs v)
    intro ys
    exact ht v _
  have pr (O : G → PMF (G × G)) := (abs_toOuterMeasure_toReal_sub_le_dist _ _ {true}).trans (cmp O)
  simp only [PMF.toOuterMeasure_apply_singleton] at pr
  have ad := hd ⟨i,hi⟩
  simp only [exact_game,Fin.val_mk] at ad
  have x := abs_le.mp (pr idR)
  have y := abs_le.mp (pr idS)
  have z := abs_le.mp ad
  rw [step,step]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  change |(TranscriptHybrid.one key idR idS F idR i j true).toReal -
    (TranscriptHybrid.one key idR idS F idS i j true).toReal| ≤ δ+2*((2*(m-1)+L:ℕ)*ε)
  change -δ ≤ (TranscriptHybrid.one key M.real M.sim actual idR i j true).toReal -
    (TranscriptHybrid.one key M.real M.sim actual idS i j true).toReal ∧ _ at z
  have h : (i:ℝ)+(j:ℝ)=((m-1:ℕ):ℝ) := by exact_mod_cast (show i+j=m-1 by dsimp [j];omega)
  have vpos := mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) ep
  push_cast
  rw [←h]
  apply abs_le.mpr
  constructor <;> linarith [x.1,x.2,y.1,y.2,z.1,z.2]

end Foundations.CommittedNativeReduction
