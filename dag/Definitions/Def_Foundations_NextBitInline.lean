import Definitions.Def_Foundations_NextBitHandler
import Definitions.Def_Foundations_ElGamal_Machines

/-! Concrete clocks for the unary-index handler and the compiled prediction game. -/
namespace Foundations.NextBitHandler
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Inline Cslib Turing

theorem moveFlags {k : ℕ} (a b : Fin k) (i : ℕ) : (NumberKit.moveN a b i).LoopFree ∧
    (NumberKit.moveN a b i).pcount = 2*i+1 := by
  induction i with
  | zero => exact ⟨trivial,rfl⟩
  | succ i ih => exact ⟨⟨trivial,trivial,ih.1⟩,by simp [NumberKit.moveN,pcount,ih.2]; omega⟩

theorem ansFlags (L i : ℕ) : (answer L i).LoopFree ∧ (answer L i).CoinFree ∧
    (answer L i).pcount = 2*i+L+7 := by
  refine ⟨⟨trivial,(moveFlags ..).1,trivial,loopFree_putW ..,trivial,trivial⟩,?_,?_⟩
  · have h := NumberKit.coinFree_moveN (1 : Fin 5) 2 i
    have g := coinFree_putW (2 : Fin 5) (true :: List.replicate L false)
    simp only [answer,CoinFree,coinFreeB,Bool.and_eq_true] at *
    exact ⟨trivial,h,trivial,g,trivial,trivial⟩
  · simp [answer,pcount,(moveFlags ..).2]; omega

theorem scanFlags (L n : ℕ) (hn : n ≤ L) : (scan L n).LoopFree ∧ (scan L n).CoinFree ∧
    (scan L n).pcount ≤ n*(4*L+20)+1 := by
  induction n with
  | zero => exact ⟨trivial,rfl,by simp [scan,nop,pcount]⟩
  | succ n ih =>
    obtain ⟨l,c,b⟩ := ih (by omega)
    obtain ⟨al,ac,ab⟩ := ansFlags L n
    refine ⟨⟨loopFree_putW ..,trivial,⟨trivial,trivial,al⟩,trivial,trivial,l⟩,?_,?_⟩
    · have e := coinFree_putW (3 : Fin 5) (unary n)
      simp only [scan,CoinFree,coinFreeB,Bool.and_eq_true] at *
      exact ⟨e,trivial,⟨trivial,trivial,ac⟩,trivial,trivial,c⟩
    · rw [Nat.succ_mul]; simp only [scan,pcount,pcount_putW,ab,unary,List.length_replicate]; omega

def count (L : ℕ) := L*(4*L+20)+3
def limit (L : ℕ) (A : Machine 1) := A.time+L+2
def clock (L : ℕ) (A : Machine 1) := count L*(2*(limit L A+count L)+5)

theorem flags (L : ℕ) : (program L).LoopFree ∧ (program L).CoinFree ∧ (program L).pcount ≤ count L := by
  obtain ⟨l,c,b⟩ := scanFlags L L le_rfl
  exact ⟨⟨trivial,l⟩,by simpa [program,nop,CoinFree,coinFreeB] using c,
    by simp [program,nop,pcount,count]; omega⟩

noncomputable def routine (L : ℕ) (A : Machine 1) (_ : Fin 1) : Routine (2+3) :=
  Routine.ofXProg (.prog (program L)) (fun _ => limit L A)

theorem state_len (w : List Bool) (s : Option ℕ) : (stateWord w s).length=w.length+2 := by
  cases s <;> simp [stateWord,fresh,spent]

theorem handles (p : PRG.Params) (w : List Bool) (hw : w.length=p.outLen) (A : Machine 1) :
    HandlesP A (routine p.outLen A) (PRG.predOracle p w) (stateWord w) (fun _ => True)
      (clock p.outLen A) 0 p.outLen where
  runs o q s hq _ := by
    have hl := flags p.outLen
    have e : XProg.law (.prog (program p.outLen)) (layout q [] (stateWord w s)) =
        (PRG.predOracle p w (o,q) s).map (fun z => layout q z.1 (stateWord w z.2)) := by
      rw [Kit.law_eq_run_flat_of_coinFree (.prog (program p.outLen)) hl.2.1]
      exact program_law p w q hw s
    rw [← e]
    apply (StreamCipher.Handler.runsIn_ofXProg (.prog (program p.outLen))
      (ElGamalM.wf_of_lf _ hl.1) _ (fun _ => limit p.outLen A) _ ?_).mono
    · change timeBoundT (program p.outLen) _ ≤ _
      apply (timeBoundT_le_pcount _ hl.1 _ (fun _ => le_rfl)).trans
      simp only [Nat.zero_mul,Nat.add_zero,clock]
      gcongr <;> exact hl.2.2
    · intro t; fin_cases t <;> simp [layout,limit,state_len,hw] <;> omega
  inv o q s _ _ z hz := by
    refine ⟨trivial,?_⟩
    cases s with
    | none =>
      change z ∈ (if q=unary q.length ∧ q.length<p.outLen then PMF.pure (w.take q.length,some q.length) else PMF.pure ([],none)).support at hz
      split at hz <;> simp only [PMF.support_pure,Set.mem_singleton_iff] at hz <;> subst z <;> simp [hw]
    | some i =>
      change z ∈ (PMF.pure ([],some i)).support at hz
      simp only [PMF.support_pure,Set.mem_singleton_iff] at hz
      simp [hz]

noncomputable def inlined (p : PRG.Params) (A : Machine 1) :=
  A.inlineOracleInit (routine p.outLen A) (PRG.paramsWord p) (p.outLen+2) (clock p.outLen A) p.outLen

theorem inlined_law (p : PRG.Params) (w : List Bool) (hw : w.length=p.outLen) (A : Machine 1) :
    (inlined p A).run (fresh w) =
      (A.runWith (PRG.predOracle p w) (PRG.paramsWord p) none).map (fun z => pairOut z.1 (stateWord w z.2)) := by
  exact A.run_inlineOracleInitP (routine p.outLen A) (PRG.paramsWord p) _ _ _ (p.outLen+2)
    (clock p.outLen A) 0 p.outLen (handles p w hw A) (by intro s _; simp [state_len,hw]) none trivial _ rfl

end Foundations.NextBitHandler
