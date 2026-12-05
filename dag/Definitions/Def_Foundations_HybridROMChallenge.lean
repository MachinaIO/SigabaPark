import Definitions.Def_Foundations_ROMProgramming
import Definitions.Def_Foundations_ROMMixture

/-! # A programmed encapsulation key in the presence of adaptive scheme calls

The last channel is the public hash. Other channels may update a separate
game state using any randomized kernel independent of the hash table.
Thus a challenge may depend on the entire earlier interaction. -/
namespace Foundations.HybridROMChallenge
open SigabaNeo Cslib ROM
variable {σ : Type} {ops : ℕ}
abbrev Calls (σ : Type) (ops : ℕ) := Fin (ops+1) × Word → σ → PMF (Word × σ)

noncomputable def handler (H : Word → ROM.Game Word) (calls : Calls σ ops)
    (q : Fin (ops+1) × Word) (s : σ × ROM.State) : PMF (Word × σ × ROM.State) :=
  if q.1 = Fin.last ops then (H q.2 s.2).map (fun r => (r.1,s.1,r.2))
  else (calls q s.1).map (fun r => (r.1,r.2,s.2))

private theorem log_update (H : Word → ROM.Game Word) (calls : Calls σ ops)
    (logged : ∀ w s r, r ∈ (H w s).support → r.2.publicLog=w::s.publicLog)
    (q : Fin (ops+1) × Word) (s : σ × ROM.State) (r : Word × σ × ROM.State)
    (hr : r ∈ (handler H calls q s).support) :
    r.2.2.publicLog = if q.1=Fin.last ops then q.2::s.2.publicLog else s.2.publicLog := by
  unfold handler at hr
  split at hr <;> rename_i h <;> obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  · simpa [h] using logged q.2 s.2 v hv
  · simp [h]

theorem programmed (p : ROM.Params) (x y : Word) (valid : x.length ≤ p.maxInput)
    (calls : Calls σ ops) (A : Machine (ops+1)) (input : Word) (init : σ) :
    let N := handler (hash p true) calls
    |(((A.runWith N input (init,empty)).map Prod.fst) [true]).toReal -
      (((A.runWith N input (init,program (record false empty x) x y)).map Prod.fst) [true]).toReal| ≤
    prob (A.runWith N input (init,empty)) (fun r => x ∈ r.2.2.publicLog) := by
  intro N
  let O := handler (override p x y) calls
  let bad := fun s : σ × ROM.State => x ∈ s.2.publicLog
  have stepN := log_update (hash p true) calls (hash_logged p)
  have stepO := log_update (override p x y) calls (override_logged p x y)
  have agree : ProbOracleComp.IdenticalUntilBad N O bad := by
    apply OracleComp.IdenticalUntilBad.probOracleComp
    constructor
    · intro q s hs a t ht
      by_cases ch : q.1=Fin.last ops
      · by_cases hit : q.2=x
        · have zeroN : N q s (a,t) = 0 := (PMF.apply_eq_zero_iff ..).mpr fun h =>
            ht (by simpa [bad,stepN q s (a,t) h,ch,hit] using
              (show x ∈ t.2.publicLog from by rw [show t.2.publicLog=_ from stepN q s (a,t) h];simp [ch,hit]))
          have zeroO : O q s (a,t) = 0 := (PMF.apply_eq_zero_iff ..).mpr fun h =>
            ht (by change x ∈ t.2.publicLog; rw [show t.2.publicLog=_ from stepO q s (a,t) h];simp [ch,hit])
          exact zeroN.trans zeroO.symm
        · simp [N,O,handler,override,ch,hit]
      · simp [N,O,handler,ch]
    · intro q s hs r hr
      change x ∈ r.2.2.publicLog
      rw [stepN q s r hr]; split
      · exact List.mem_cons_of_mem _ hs
      · exact hs
    · intro q s hs r hr
      change x ∈ r.2.2.publicLog
      rw [stepO q s r hr]; split
      · exact List.mem_cons_of_mem _ hs
      · exact hs
  let rep := fun s : σ × ROM.State => (s.1,install s.2 x y)
  have repr (q) (s : σ × ROM.State) : (O q s).map (fun r => (r.1,rep r.2)) = N q (rep s) := by
    by_cases ch : q.1=Fin.last ops
    · simp only [O,N,handler,ch,if_true,rep,PMF.map_comp]
      rw [← override_rep p x y q.2 valid s.2,PMF.map_comp]
      rfl
    · simp [O,N,handler,ch,rep,PMF.map_comp,Function.comp_def]
  have proj := ProbOracleComp.runWith_map_state O N rep repr (A.machine.runOracle A.time input) (init,empty)
  have out := congrArg (PMF.map Prod.fst) proj
  simp only [PMF.map_comp] at out
  have eq : (A.runWith O input (init,empty)).map Prod.fst =
      (A.runWith N input (init,program (record false empty x) x y)).map Prod.fst := out
  exact eq ▸ identicalUntilBad A N O bad agree input (init,empty)

end Foundations.HybridROMChallenge
