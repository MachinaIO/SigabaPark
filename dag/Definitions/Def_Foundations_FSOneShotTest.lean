import Definitions.Def_Foundations_FSAdaptiveHybrid

/-! # Stateful computational-HVZK distinguisher in the programmable ROM
The adapter carries the actual challenger's consumed flag through the adaptive
execution. Whenever the selected proof request is reached the flag is fresh. A
malformed request also consumes its position. The whole local test uses at most
one conversation, even if the attacker returns to the same proof or hash point. -/
namespace Foundations.FSOneShotTest
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FiatShamirROMComputational FSAdaptiveHybrid
open scoped ENNReal

variable (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params)

def push (q : Query) (s : S) (v : Word × ROM.State) (done : Bool) : Word × (S × Bool) :=
  ((tick q s v).1,(tick q s v).2,done)

noncomputable def live (b : Bool) (j : ℕ) (q : Query) (st : S × Bool) : PMF (Word × (S × Bool)) :=
  if q.1=0 ∧ st.1.1=j then
    match request R q.2 with
    | none => PMF.pure (push q st.1 ([],st.1.2) st.2)
    | some (x,y) => (chvzkOracle R p I b (0,encodeTuple [R.encX x,R.encY y]) st.2).map fun r =>
      push q st.1 (post (R.encY y) st.1.2 r) r.2
  else (kernel R p I h (decide (st.1.1<j)) q st.1.2).map fun v => push q st.1 v st.2

def invariant (j : ℕ) (st : S × Bool) := st.2=true → j<st.1.1

theorem preserve (b : Bool) (j : ℕ) (q : Query) (s : S × Bool) (ok : invariant j s)
    (a : Word) (s' : S × Bool) (mem : (a,s') ∈ (live R p I h b j q s).support) :
    invariant j s' := by
  unfold live at mem
  split at mem
  · rename_i pivot
    have grow : j<s.1.1+proofCost q := by simp [proofCost,pivot.1,pivot.2]
    split at mem
    · rw [PMF.mem_support_pure_iff] at mem
      have e : s' = (push q s.1 ([],s.1.2) s.2).2 := congrArg Prod.snd mem
      rw [e]
      exact fun _ => grow
    · obtain ⟨v,_,eq⟩ := (PMF.mem_support_map_iff ..).mp mem
      have e : (push q s.1 _ v.2).2 = s' := congrArg Prod.snd eq
      rw [← e]
      exact fun _ => grow
  · obtain ⟨v,_,eq⟩ := (PMF.mem_support_map_iff ..).mp mem
    have hh : invariant j (push q s.1 v s.2).2 := fun yes => by
      have lt := ok yes
      change j < s.1.1+proofCost q
      omega
    have e : (push q s.1 v s.2).2 = s' := congrArg Prod.snd eq
    rw [← e]
    exact hh

theorem step (b : Bool) (j : ℕ) (q : Query) (s : S × Bool) (ok : invariant j s) :
    (live R p I h b j q s).map (Prod.map id Prod.fst) =
    adapter R p I h (fun w => chvzkOracle R p I b (0,w) false) j q s.1 := by
  by_cases hit : q.1=0 ∧ s.1.1=j
  · have fresh : s.2=false := by
      cases e : s.2 <;> try rfl
      have := ok e
      omega
    simp only [live,adapter,hit,and_self,ite_true,fresh]
    cases req : request R q.2 with
    | none => rw [PMF.pure_map,PMF.pure_map]; rfl
    | some xy => rcases xy with ⟨x,y⟩; simp [PMF.map_comp,Function.comp_def,push]
  · simp [live,adapter,hit,PMF.map_comp,Function.comp_def,push]

noncomputable def oneShot (A : Machine 2) (input : Word) (k : ℕ) (b : Bool) :=
  (Probability.PMF.uniformOfFintype (Fin (2^k))).bind fun i =>
    (A.runWith (live R p I h b i.val) input ((0,empty),false)).map fun r => decide (r.1=[true])

theorem same (A : Machine 2) (input : Word) (k : ℕ) (b : Bool) :
    oneShot R p I h A input k b = uniformTest R p I h A input k b := by
  unfold oneShot uniformTest
  apply congrArg
  funext i
  have law := ProbOracleComp.runWith_map_state_of_invariant _ _ Prod.fst (invariant i.val)
    (preserve R p I h b i.val) (step R p I h b i.val) (A.machine.runOracle A.time input)
    ((0,empty),false) (by simp [invariant])
  unfold test Machine.runWith
  rw [← law,PMF.map_comp]
  rfl

end Foundations.FSOneShotTest
