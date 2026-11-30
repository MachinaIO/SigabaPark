import Definitions.Def_Foundations_ConversationHybridError

/-! # Uniform native hybrid bound for computationally simulated conversations

Each terminal machine tests a completed transcript tuple; it receives the
public challenge in a separate field and the split is fixed by its index.
The reduction itself prepares the queue and makes all local sampler calls. -/
namespace Foundations.ConversationNativeBound
open SigabaNeo Cslib Probability.PMF ConversationBatch
variable {K V : Type}

/-- The local sampler laws are allowed to differ from ideal honest and simulated laws.
The terminal test has no sampler or challenger access. -/
structure Components (Q : ℕ) (finish : K → List V → PMF Bool) where
  key : K → W
  view : V → W
  verdict : W → Bool
  real : K → PMF V
  sim : K → PMF V
  R : Machine
  S : Machine
  D : Fin Q → Machine
  width : ℕ
  rwid : R.time ≤ width
  swid : S.time ≤ width
  kwid : ∀ k,(key k).length ≤ width
  vwid : ∀ v,(view v).length ≤ width
  real_law : ∀ k,R.run (key k) = (real k).map view
  sim_law : ∀ k,S.run (key k) = (sim k).map view
  test_law : ∀ i k v (a b : List V), a.length=i.val → b.length=Q-(i.val+1) →
    ((D i).run (encodeTuple ([key k,view v]++a.map view++b.map view))).map verdict =
    finish k (a++v::b)

variable {Q : ℕ} {finish : K → List V → PMF Bool}
noncomputable def tester (C : Components Q finish) (i : Fin Q) :=
  ConversationQueue.machine C.R C.S (C.D i) C.width i.val (Q-(i.val+1))
noncomputable def game (C : Components Q finish) (keys : PMF K) (O : K → PMF V) (i : Fin Q) :=
  ConversationHybridTest.test keys C.key C.view O (tester C i) C.verdict

theorem exact_game (C : Components Q finish) (keys : PMF K) (O : K → PMF V) (i : Fin Q) :
    game C keys O i = TranscriptHybrid.one keys C.real C.sim finish O i.val (Q-(i.val+1)) :=
  ConversationHybridTest.one keys C.key C.view C.real C.sim O C.R C.S (C.D i) C.width _ _
    C.verdict finish C.rwid C.swid C.kwid C.vwid C.real_law C.sim_law (C.test_law i)

theorem uniform : ∃ c d : ℕ, ∀ {K V : Type} {Q : ℕ} {finish : K → List V → PMF Bool}
    (C : Components Q finish) (i : Fin Q), (tester C i).cost ≤
      c*(C.width+Q+C.R.cost+C.S.cost+(C.D i).cost+1)^d := by
  obtain ⟨c,d,h⟩ := ConversationQueue.uniform
  refine ⟨c,d,?_⟩
  intro K V Q finish C i
  apply (h ..).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have := i.isLt
  omega

variable [Fintype K] [Fintype V]
theorem hop (C : Components Q finish) (keys : PMF K) (R S : K → PMF V) (i : Fin Q)
    (e f δ : ℝ) (hr : ∀ k,dist (C.real k) (R k) ≤ e) (hs : ∀ k,dist (C.sim k) (S k) ≤ f)
    (adv : |(game C keys R i true).toReal-(game C keys S i true).toReal| ≤ δ) :
    TranscriptHybrid.advantage keys R S finish i.val (Q-(i.val+1)) ≤
      δ+2*(i.val*e+(Q-(i.val+1) : ℕ)*f) := by
  rw [exact_game,exact_game] at adv
  exact ConversationHybridError.advantage keys C.real C.sim R S finish _ _ e f δ hr hs adv

theorem replacement (C : Components Q finish) (keys : PMF K) (R S : K → PMF V)
    (ε δ : ℝ) (pos : 0 ≤ ε) (hr : ∀ k,dist (C.real k) (R k) ≤ ε)
    (hs : ∀ k,dist (C.sim k) (S k) ≤ ε)
    (adv : ∀ i, |(game C keys R i true).toReal-(game C keys S i true).toReal| ≤ δ) :
    |(TranscriptHybrid.experiment keys R S finish Q 0 true).toReal -
      (TranscriptHybrid.experiment keys R S finish 0 Q true).toReal| ≤ Q*(δ+2*((Q-1:ℕ)*ε)) := by
  apply TranscriptHybrid.replacement
  intro i hi
  have e := hop C keys R S ⟨i,hi⟩ ε ε δ hr hs (adv _)
  have k : i+(Q-(i+1))=Q-1 := by omega
  simpa only [Fin.val_mk,←add_mul,←Nat.cast_add,k] using e

/-- A finite-precision terminal continuation may itself run a verifier or a
repeated challenge experiment. Its error enters once on each side. -/
theorem terminal_hop (C : Components Q finish) (keys : PMF K) (R S : K → PMF V)
    (ideal : K → List V → PMF Bool) (i : Fin Q) (ε η δ : ℝ)
    (hr : ∀ k,dist (C.real k) (R k) ≤ ε) (hs : ∀ k,dist (C.sim k) (S k) ≤ ε)
    (hf : ∀ k xs,dist (finish k xs) (ideal k xs) ≤ η)
    (adv : |(game C keys R i true).toReal-(game C keys S i true).toReal| ≤ δ) :
    TranscriptHybrid.advantage keys R S ideal i.val (Q-(i.val+1)) ≤ δ+2*((Q-1:ℕ)*ε+η) := by
  let j := Q-(i.val+1)
  have cmp (O : K → PMF V) : dist (TranscriptHybrid.one keys C.real C.sim finish O i.val j)
      (TranscriptHybrid.one keys R S ideal O i.val j) ≤ i.val*ε+(j*ε+η) := by
    apply ConversationHybridError.mix
    intro k
    apply ConversationHybridError.block _ _ _ _ _ _ _ (hr k)
    intro a
    apply ConversationHybridError.mix
    intro v
    exact ConversationHybridError.block _ _ _ _ _ _ _ (hs k) (fun b => hf k (a++v::b))
  have pr (O : K → PMF V) := (abs_toOuterMeasure_toReal_sub_le_dist _ _ {true}).trans (cmp O)
  simp only [PMF.toOuterMeasure_apply_singleton] at pr
  have x := abs_le.mp (pr R)
  have y := abs_le.mp (pr S)
  rw [exact_game,exact_game] at adv
  have z := abs_le.mp adv
  have eq : i.val+j=Q-1 := by unfold j;have := i.isLt;omega
  have loss : i.val*ε+(j*ε+η)=(Q-1:ℕ)*ε+η := by rw [←add_assoc,←add_mul,←Nat.cast_add,eq]
  rw [loss] at x y
  unfold TranscriptHybrid.advantage
  dsimp [j] at x y
  apply abs_le.mpr
  constructor <;> linarith [x.1,x.2,y.1,y.2,z.1,z.2]

end Foundations.ConversationNativeBound
