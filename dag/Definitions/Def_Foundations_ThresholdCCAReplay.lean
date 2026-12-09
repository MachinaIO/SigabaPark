import Definitions.Def_Foundations_ThresholdDecLogWidth
import Definitions.Def_Foundations_Cascade_RedLookup

/-! # Checking challenge replays against the ordinary CCA oracle and the local AD history -/
namespace Foundations.ThresholdCCAReplay
open SigabaNeo SigabaNeo.Tape.Prog Turing GlueP Cslib GenericThresholdDecC GGM GGMHM Cascade.RedLookup ElGamalM
open GenericThresholdSig (Word)

/-- The ordinary oracle already rejects a repeated component, even when the new AD is fresh. -/
theorem open_component (b : PKE.Params) (E : Impl PKE.sig) (bit : Bool) (pk sk c d : Word)
    (log : Hybrid.ChallengeLog) :
    Adaptive.targetDec (PKE.ccaOracle b E false bit pk sk) log c d (log.map Prod.fst) =
    ((PKE.ccaOracle b E false bit pk sk) (PKE.decOp,c) (log.map Prod.fst)).map
      (fun r => (GenericThresholdDec.untag d r.1,r.2)) := by
  by_cases h : c ∈ log.map Prod.fst
  · simp [Adaptive.targetDec,h,PKE.ccaOracle,PKE.decOp,PKE.encOp,GenericThresholdDec.untag,PMF.pure_map]
  · simp [Adaptive.targetDec,h]

def entry (d : Word) : Word × Bool × Word := (d,true,[])
def table (log : Hybrid.ChallengeLog) := (log.map Prod.snd).map entry
def history (log : Hybrid.ChallengeLog) := tableWord (table log)

theorem lookup (log : Hybrid.ChallengeLog) (d : Word) :
    lookV (table log) d = if d ∈ log.map Prod.snd then some (true,[]) else none := by
  induction log with
  | nil => simp [table,lookV]
  | cons z log ih =>
    by_cases h : z.2=d
    · simp [table,lookV,entry,h]
    · have mem : d ∈ (z::log).map Prod.snd ↔ d ∈ log.map Prod.snd := by
        change d ∈ z.2 :: log.map Prod.snd ↔ _
        simp [Ne.symm h]
      simp only [mem]
      simpa [table,lookV,entry,h] using ih

theorem append_record (log : Hybrid.ChallengeLog) (c d : Word) :
    history (log++[(c,d)]) = history log ++ MultiTapeTM.frame (encE (entry d)) := by
  simp [history,table,tableWord,encodeTuple_append',encodeTuple_cons,encodeTuple_nil]

theorem width (log : Hybrid.ChallengeLog) (T D : ℕ) (hn : log.length≤T)
    (hd : ∀ z ∈ log,z.2.length≤D) : (history log).length ≤ T*(2*(2*D+6)+1) := by
  have fit : ∀ e ∈ table log,EntOK (2*D+6) e := by
    intro e he
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    have := hd z hz
    simp [EntOK,encE,entry,GGM.length_encodeTuple'];omega
  exact (length_tableWord _ _ fit).trans (Nat.mul_le_mul_right _ (by simpa [table] using hn))

noncomputable def machine (T D B : ℕ) := lookupM (2*D+6) T B

theorem check_ad (log : Hybrid.ChallengeLog) (d : Word) (T D B : ℕ) (hn : log.length≤T)
    (hd : ∀ z ∈ log,z.2.length≤D) (hB : (encodeTuple [d,history log]).length≤B) :
    (machine T D B).run (encodeTuple [d,history log]) =
      PMF.pure (if d ∈ log.map Prod.snd then encodeTuple [[true],[true],[]] else encodeTuple [[],[],[]]) := by
  rw [machine,history,run_lookupM _ _ _ _ _ (by simpa [table] using hn) _ hB,lookup]
  · split <;> rfl
  · intro e he
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    have := hd z hz
    simp [EntOK,encE,entry,GGM.length_encodeTuple'];omega

theorem cost (T D B : ℕ) : (machine T D B).cost ≤
    KM * (B + 2*(8*(B+1)+2) + (T*(32*(2*D+6)+25)+1 + (3*(5*(2*D+7)+2)+1)) + 2)^2 :=
  cost_lookupM ..

end Foundations.ThresholdCCAReplay
