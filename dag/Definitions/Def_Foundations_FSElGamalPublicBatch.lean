import Definitions.Def_Foundations_FSCCAFirstBatch
import Definitions.Def_Foundations_FSElGamalSavedFork

/-! # Public-only saved-prefix coupling for signed ElGamal parallel-CCA
Run to the first legal decryption batch, then retry every eligible public hash
from its actual saved continuation. Neither phase calls secret-key decryption.
The whole vector of failure indicators has the same law as the experiment
capturing the batch in the presence of real decryption. -/
namespace Foundations.FSElGamalPublicBatch
open Cslib SigabaNeo ROM FSSavedRun FSCCASaved FSCCAFirstBatch FiatShamirROMParallelCCA
open scoped ENNReal
abbrev Fr := Frame Query St Word
variable (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool) (pk : Word)
def eligible (f : Option Fr) : Option Fr := f.filter (fun fr => fresh h fr.1.1 fr.1.2.1)

private theorem blocked (q : Query) (s : St) (xs : List Word) (cap : capture q s=some xs) :
    fresh h q s=false := by
  obtain ⟨s,old⟩ := s
  cases old with
  | some ys => simp [fresh]
  | none => by_cases port : q.1=1
            · simp [fresh,port]
            · simp [capture,port] at cap

private theorem dead (L : Batch) (P : Split.Prog Query Word Word) (s : Session) (xs : List Word)
    (hist : History Query St Word) (mem : hist ∈ (walk (observed h p I b pk L) P (s,some xs)).support)
    (j : ℕ) : eligible h hist.2[j]?=none := by
  induction P using PFunctor.FreeM.recOn generalizing s hist j with
  | pure a => simp [walk] at mem;subst hist;simp [eligible]
  | liftBind op k ih =>
    cases op with
    | inl n =>
      obtain ⟨a,_,hk⟩ := (PMF.mem_support_bind_iff ..).mp mem
      exact ih a s hist hk j
    | inr q =>
      obtain ⟨a,ha,rest⟩ := (PMF.mem_support_bind_iff ..).mp mem
      obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
      obtain ⟨hist,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp rest
      cases j with
      | zero => simp [eligible,fresh]
      | succ j => exact ih r.1 r.2 hist hk j

theorem truncate (L : Batch) (P : Split.Prog Query Word Word) (st : St)
    (hist : History Query St Word) (mem : hist ∈ (walk (observed h p I b pk L) P st).support)
    (j : ℕ) : eligible h hist.2[j]? = eligible h (hist.2.takeWhile before)[j]? := by
  induction P using PFunctor.FreeM.recOn generalizing st hist j with
  | pure a => simp [walk] at mem;subst hist;rfl
  | liftBind op k ih =>
    cases op with
    | inl n =>
      obtain ⟨a,_,hk⟩ := (PMF.mem_support_bind_iff ..).mp mem
      exact ih a st hist hk j
    | inr q =>
      obtain ⟨a,ha,rest⟩ := (PMF.mem_support_bind_iff ..).mp mem
      obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
      obtain ⟨hist,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp rest
      cases cap : capture q st with
      | none =>
        cases j with
        | zero => simp [List.takeWhile_cons,before,cap]
        | succ j => simpa [List.takeWhile_cons,before,cap] using ih r.1 _ hist hk j
      | some xs =>
        have e := blocked h q st xs cap
        cases j with
        | zero => simp [List.takeWhile_cons,before,cap,eligible,e]
        | succ j =>
          simp only [List.getElem?_cons_succ,List.takeWhile_cons,before,cap,Option.isNone_some,Bool.false_eq_true,
            ite_false,List.getElem?_nil,eligible,Option.filter_none]
          apply dead h p I b pk L (k r.1) r.2 xs hist _ j
          simpa only [cap] using hk

variable (f : Word → Word → List Word → Option Word)
noncomputable def trial (n : ℕ) (seen : Seen) : Option Fr → PMF Bool
  | none => PMF.pure false
  | some fr => FSReplayFailure.monitor
      (FSMultiReplay.row h.outLen (FSSavedRows.cont (observed h p I b pk FSCCAPublicReplay.dummy) (fresh h)
        install (FSCCASaved.select f) (.inr fr.1))) n (fr.2,seen.bind (f fr.1.1.2 fr.2))

noncomputable def publicRun (A : Machine 3) (s : Session) (n : ℕ) :=
  (stop h p I b pk (A.machine.runOracle A.time (PKE.view p pk)) s).bind fun l =>
    Cslib.Probability.PMF.pi (fun i : Fin A.time => trial h p I b pk f n l.1 (eligible h l.2[i.val]?))

private theorem position (n j : ℕ) (hist : History Query St Word) (d : Word) :
    let v := FSSavedRows.view (fresh h) (FSCCASaved.select f) d (observe j hist)
    FSReplayFailure.monitor (FSMultiReplay.row h.outLen (FSSavedRows.cont
      (observed h p I b pk FSCCAPublicReplay.dummy) (fresh h) install (FSCCASaved.select f) v.1)) n v.2 =
    trial h p I b pk f n hist.1.2.2 (eligible h hist.2[j]?) := by
  dsimp only
  cases e : hist.2[j]? with
  | none => simp [observe,e,FSSavedRows.view,eligible,trial,FSReplayFailure.monitor]
  | some fr =>
    by_cases good : fresh h fr.1.1 fr.1.2.1=true <;>
      simp [observe,e,FSSavedRows.view,eligible,Option.filter,trial,good,FSCCASaved.select,FSReplayFailure.monitor]

theorem joint (L : Batch) (A : Machine 3) (s : Session) (n : ℕ) :
    FSReplayFailure.joint h.outLen n (paths h p I b pk L f A s) (fun _ =>
      FSSavedRows.cont (observed h p I b pk FSCCAPublicReplay.dummy) (fresh h) install (FSCCASaved.select f)) =
    publicRun h p I b pk f A s n := by
  rw [publicRun,← FSCCAFirstBatch.joint h p I b pk L]
  simp only [FSReplayFailure.joint,paths,FSSavedRows.paths,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support
  intro hist mem
  have eq (d : Word) (i : Fin A.time) := (position h p I b pk f n i.val hist d).trans
    (congrArg (trial h p I b pk f n hist.1.2.2) (truncate h p I b pk L _ _ hist mem i.val))
  simp only [eq,PMF.bind_const]
  rfl

theorem failure (A : Machine 3) (s : Session) (n : ℕ) :
    (publicRun h p I b pk f A s n).toOuterMeasure {v | ∃ i, v i=true} ≤
      A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ)) := by
  rw [← joint h p I b pk f FSCCAPublicReplay.dummy]
  exact FSCCAPublicReplay.failure h p I b pk _ f A s n
end Foundations.FSElGamalPublicBatch
