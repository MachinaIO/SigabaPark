import Definitions.Def_Foundations_FDHAdaptiveGuessLoss

/-! # The extra verification query in adaptive full-domain hashing
After the two-port machine stops, a well-formed fresh candidate is
verified by querying the very same simulated hash table. Thus the query
budget for its planted-image experiment is the machine clock plus one. -/
namespace Foundations.FDHAdaptiveVerification
open Classical SigabaNeo Cslib ROM FDHROM FDHAdaptiveGuess FDHAdaptiveGuessLoss
abbrev Result := Option (Word × Word × Bool)

noncomputable def finish (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word) (out : Word) : Client Result :=
  match decodeArgs 2 out with
  | some [m,sg] => if allowed m && decide (m.length≤h.maxInput) && decide (sg.length=h.outLen) then do
      let y ← ProbOracleComp.query (1,m)
      return some (m,sg,decide (f sg=y))
    else pure none
  | _ => pure none

noncomputable def verified (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word) (A : Machine 2) (input : Word) :=
  (A.machine.runOracle A.time input) >>= finish h allowed f

def accepted (m : Word) : Result → Bool
  | some (j,_,b) => (m==j) && b
  | none => false

theorem budget (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word) (A : Machine 2) (input : Word) :
    (verified h allowed f A input).IsCostBounded charge (A.time+1) := by
  have cap := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time input).1
  have native : (A.machine.runOracle A.time input).IsCostBounded charge A.time :=
    cap.of_le fun q => by rcases q with _|_ <;> simp [charge]
  apply native.bind
  intro out
  unfold finish
  split
  · split
    · change ((OracleComp.query (.inr (1,_))) >>= _).IsCostBounded charge (1+0)
      apply (OracleComp.IsCostBounded.query _).bind
      intro;exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _

theorem cached (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word) (out m : Word)
    (s : State) (r : Result × State) (hr : r∈(ProbOracleComp.runWith (simulated h allowed f) (finish h allowed f out) s).support)
    (win : accepted m r.1=true) : r.2.table.lookup m≠none := by
  unfold finish at hr
  split at hr
  next j sg eq =>
    split at hr
    next legal =>
      have room : j.length≤h.maxInput := by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp legal).1).2
      simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.mem_support_bind_iff] at hr
      obtain ⟨z,hz,hout⟩ := hr
      simp [ProbOracleComp.runWith_pure] at hout
      subst r
      have same : m=j := by simpa [accepted] using (Bool.and_eq_true_iff.mp win).1
      subst j
      rw [←FDHAdaptiveCacheView.drawLaw] at hz
      obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      cases old : s.table.lookup m <;> simp [FDHAdaptiveCacheView.draw,FDHAdaptiveSlot.supply,isPublic,room,old,program,record,List.lookup]
    next => simp [ProbOracleComp.runWith_pure] at hr;subst r;simp [accepted] at win
  next => simp [ProbOracleComp.runWith_pure] at hr;subst r;simp [accepted] at win

theorem loss (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word) (A : Machine 2) (input : Word) :
    let C := verified h allowed f A input
    ∃ j : Fin (A.time+1),prob (ProbOracleComp.runWith (simulated h allowed f) C empty)
      (fun r => ∃ m,accepted m r.1=true ∧ m∉r.2.schemeLog) ≤
      (A.time+1 : ℕ)*prob ((uniformWord h.outLen).bind fun x =>
        atSlot h allowed f accepted (some (f x)) C j empty) (·=true) := by
  intro C
  obtain ⟨j,hj⟩ := bound h allowed f C A.time (budget ..) accepted
  refine ⟨j,le_trans ?_ hj⟩
  unfold prob
  apply ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
  apply PMF.toOuterMeasure_mono
  rintro r ⟨⟨m,win,unsigned⟩,hr⟩
  change r∈(ProbOracleComp.runWith _ (_ >>= _) _).support at hr
  rw [ProbOracleComp.runWith_bind] at hr
  obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hr
  exact ⟨m,win,cached h allowed f z.1 m z.2 r hz win,unsigned⟩
end Foundations.FDHAdaptiveVerification
