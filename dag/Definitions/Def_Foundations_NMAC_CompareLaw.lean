import Definitions.Def_Foundations_NMAC_ComparePost

/-! # The host-oracle law of the NMAC comparison driver -/
namespace Foundations.NMAC.ComparePhase
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeMachine Foundations.MRoutine

def GoodWord (B : ℕ) (w : List Bool) := w = [] ∨
  ∃ q r, w = encodeTuple [q,r] ∧ q.length ≤ B ∧ r.length ≤ B

noncomputable def program (w : List Bool) (lim : ℕ) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Store 8 × List Bool) :=
  match decodeArgs 2 w with
  | some [q,r] => (fun ab => (finalStore q r lim ab,[decide (ab.1 = ab.2)])) <$> replies q r lim
  | _ => pure (run rejectP (inputStore 0 []),[false])

private theorem noPair : decodeArgs 2 [] = none := by
  cases eq : decodeArgs 2 [] with
  | none => rfl
  | some ws =>
    obtain ⟨x,y,_,h⟩ := PRFMAC.TapeRed.decodeArgs_two eq
    have hh := congrArg List.length h
    rw [PRFMAC.length_two] at hh
    simp at hh

theorem runs_post (B lim : ℕ) (w : List Bool) (hw : GoodWord B w) (x out : List Bool) :
    (post B lim).RunsWords x (inputStore 0 w) out (postTime B lim)
      (program w lim) Prod.fst Prod.snd := by
  rcases hw with rfl | ⟨q,r,rfl,hq,hr⟩
  · rw [program,noPair]
    have h := (runs_empty B lim x out).of_map
      (fun _ => (run rejectP (inputStore 0 []),[false])) Prod.fst Prod.snd
    simpa using h
  · rw [program,show decodeArgs 2 (encodeTuple [q,r]) = some [q,r] from
      PRFMAC.TapeRed.decodeArgs_encodeTuple [q,r]]
    exact (runs_valid B lim q r hq hr x out).of_map _ Prod.fst Prod.snd

private theorem pf_bounded (p : PrefixFreePRF.Params) (g : List (List Bool) → PMF (List Bool))
    (lim : ℕ) (hg : ∀ xs, PrefixFreePRF.IsInput p xs → ∀ y ∈ (g xs).support, y.length = lim)
    (q : Fin 1 × List Bool) (st : VTab) (hst : ∀ e ∈ st, e.2.length ≤ lim)
    (z) (hz : z ∈ (PrefixFreePRF.pfOracle p g q st).support) :
    z.1.length ≤ lim ∧ ∀ e ∈ z.2, e.2.length ≤ lim := by
  unfold PrefixFreePRF.pfOracle at hz
  split at hz
  · split at hz
    · rename_i hv
      split at hz
      · rename_i e he
        rw [PMF.mem_support_pure_iff] at hz; subst z
        exact ⟨hst _ (List.mem_of_find?_eq_some he),hst⟩
      · obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        have h := (hg _ hv.2.1 y hy).le
        exact ⟨h,fun e he => by
          rcases List.mem_append.mp he with hm|hm
          · exact hst e hm
          · obtain rfl := List.mem_singleton.mp hm; exact h⟩
    · rw [PMF.mem_support_pure_iff] at hz; subst z
      exact ⟨Nat.zero_le _,hst⟩
  · rw [PMF.mem_support_pure_iff] at hz; subst z
    exact ⟨Nat.zero_le _,hst⟩

theorem law_program (p : PrefixFreePRF.Params) (g : List (List Bool) → PMF (List Bool))
    (lim : ℕ) (hg : ∀ xs, PrefixFreePRF.IsInput p xs → ∀ y ∈ (g xs).support, y.length = lim)
    (w : List Bool) :
    (ProbOracleComp.runWith (PrefixFreePRF.pfOracle p g) (program w lim) []).map
      (fun z => z.1.2) = PairMachine.compareWord p g w := by
  unfold program PairMachine.compareWord
  generalize decodeArgs 2 w = d
  split
  · rename_i _ q r
    rw [ProbOracleComp.runWith_map,law_replies,PMF.map_comp,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro a ha
    have h := pf_bounded p g lim hg (0,q) [] (by simp) a ha
    rw [PMF.map_comp,← PMF.bind_pure_comp,← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro b hb
    have hb' := pf_bounded p g lim hg (0,r) a.2 h.2 b hb
    simp [Function.comp_def,List.take_of_length_le h.1,List.take_of_length_le hb'.1]
  · split <;> simp_all

theorem prep_good (s k n m s' : ℕ) (A : Machine 1) (w : List Bool)
    (hw : w ∈ (PairMachine.prepLaw s k n m s' A).support) :
    GoodWord w.length w := by
  obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hw
  obtain ⟨i,_,hi⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨j,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hi
  unfold PairMachine.output
  split
  · right
    refine ⟨_,_,rfl,?_,?_⟩ <;> rw [PRFMAC.length_two] <;> omega
  · exact Or.inl rfl

end Foundations.NMAC.ComparePhase
