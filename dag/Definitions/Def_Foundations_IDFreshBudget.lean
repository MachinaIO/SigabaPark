import Definitions.Def_Foundations_IDSingleChallenge
/-! # Sharp challenge budget of the normalized four-channel attacker
A first open removes one unused slot. Finishing and reusing slots never
create slots, so the entire pure program needs just r independent challenges. -/
namespace Foundations.IDFreshBudget
open SigabaNeo Cslib IDNamedFork IDNormalSlot IDNormalHost IDSingleChallenge IDNormalQueries
def unused {h : ℕ} : Slot h → Bool | .unused => true | _ => false
def free {r h : ℕ} (ss : Fin r → Slot h) := Finset.univ.filter fun j => unused (ss j)
private theorem erase {r h : ℕ} (ss : Fin r → Slot h) (i : Fin r) (a : Slot h) (ha : unused a=false) :
    free (Function.update ss i a)=(free ss).erase i := by
  ext j;by_cases e : j=i <;> simp [free,Function.update_apply,e,ha]
private theorem finish_le {r h : ℕ} (good : W → W → W → Prop) (ss : Fin r → Slot h) (i : Fin r) (w : W) :
    (free (Function.update ss i (finish good (ss i) w).2)).card≤(free ss).card := by
  apply Finset.card_le_card
  intro j hj
  by_cases e : j=i
  · subst j
    simp only [free,Finset.mem_filter,Finset.mem_univ,true_and,Function.update_self] at hj ⊢
    cases v : ss i with
    | unused => rfl
    | closed t c z => simp [v,finish,unused] at hj
    | pending t c => cases z : SchnorrID.finZ w <;> simp [v,finish,z,unused] at hj
  · simpa [free,Function.update_of_ne e] using hj
private theorem one {r h : ℕ} {X : Type} (good : W → W → W → Prop) (q : Fin 4 × W) (s : S r h × List W)
    (k : W × (S r h × List W) → OracleComp (Challenges h) X)
    (hk : ∀ a,(k a).IsQueryBounded (free a.2.1.2).card) :
    ((lowerStep good q s) >>= k).IsQueryBounded (free s.1.2).card := by
  obtain ⟨⟨b,ss⟩,ts⟩ := s
  simp only [lowerStep,OracleComp.withSampleList,IDNormalQueries.step]
  split
  · split <;> simp [OracleComp.interpret_pure,OracleComp.interpret_bind,OracleComp.interpret_query,choose,pure_bind] <;> apply hk
  · split
    · simp [OracleComp.interpret_pure];apply hk
    · cases b
      · simp [OracleComp.interpret_pure];apply hk
      · simp only [ite_true,Bool.true_eq]
        cases v : IDRepeatedHost.readSlot (r:=r) q.2 with
        | none => simp [OracleComp.interpret_pure];apply hk
        | some pair =>
          obtain ⟨i,w⟩ := pair
          dsimp only
          split
          · cases st : ss i with
            | pending t c => simp [OracleComp.interpret_pure];apply hk
            | closed t c z => simp [OracleComp.interpret_pure];apply hk
            | unused =>
              simp only [OracleComp.interpret_bind,OracleComp.interpret_query,choose,OracleComp.interpret_pure,
                map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_apply,openReply]
              have card := Finset.card_erase_add_one (s:=free ss) (a:=i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [st];rfl⟩)
              rw [← card]
              apply OracleComp.IsCostBounded.liftBind
              intro c
              simpa only [erase ss i (.pending w c) rfl] using hk (((encodeTuple [[],List.ofFn c]),(true,Function.update ss i (.pending w c)),ts.tail))
          · simp [OracleComp.interpret_pure]
            exact (hk _).mono (finish_le good ss i w)
private theorem bounded {r h : ℕ} {X : Type} (good : W → W → W → Prop) (u : OracleComp Raw X) (s : S r h × List W) :
    ((OracleComp.interpret (lowerStep good) u).run s).IsQueryBounded (free s.1.2).card := by
  induction u using OracleComp.induction generalizing s with
  | pure x => simp [OracleComp.interpret_pure];exact .pure .. 
  | query_bind q k ih =>
    simp only [OracleComp.interpret_bind,OracleComp.interpret_query,StateT.run_bind]
    apply one
    intro a;exact ih a.1 a.2
theorem sharp (r h : ℕ) (A : Machine 4) (x bits : W) (views : List W) (good : W → W → W → Prop) :
    (IDSingleChallenge.program (r:=r) (h:=h) A x bits views good).IsQueryBounded r := by
  simpa [IDSingleChallenge.program,empty,free,unused] using bounded good (A.machine.runCoins IDSingleChallenge.ask bits x) (empty r h,views)
theorem bank (r h : ℕ) (A : Machine 4) (x bits : W) (views : List W) (good : W → W → W → Prop) :
    let u := IDSingleChallenge.program (r:=r) (h:=h) A x bits views good
    OracleComp.interpret (fresh h) u=(Probability.PMF.uniformOfFintype (Fin r → C h)).map fun v =>
      (OracleComp.runWithAnswers (fun _ => false) u (List.ofFn v)).1 := by
  exact OracleComp.interpret_uniform_eq _ _ (sharp r h A x bits views good)
end Foundations.IDFreshBudget
