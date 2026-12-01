import Definitions.Def_Foundations_OPRFOneMoreTargetTransactions

/-! # Public capacity and joint execution of the initialized two-channel target
The receiver clock fixes the number of challenge tickets before execution.
The physical host records exactly the ordered bank visible to the private
cache even when no receiver operation consumes a ticket. -/
namespace Foundations.OPRFOneMoreInitializedTarget
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView
open OPRFOneMoreDriverPorts OPRFOneMoreTargetDriver OPRFOneMoreTargetTransactions OPRFOneMoreBankExecution
open OPRFOneMoreNativePorts OPRFOneMorePreload
variable {G : Type} [DecidableEq G]
def bankCap (N w : ℕ) := 200*(N+1)*(w+1)

theorem room (C : Codec G Word) (N w : ℕ) (width : ∀ g,(C.group g).length ≤ w) (xs : List G)
    (hs : xs.length ≤ N) :
    (encodeTuple [store C [] {} xs,[]]).length ≤ bankCap N w ∧
      ∀ g,(encodeTuple [C.group g,store C [] {} xs]).length ≤ bankCap N w := by
  have h : (words C xs).length ≤ N*(2*w+1) := by
    apply (Glue.length_encodeTuple_le _ w ?_).trans
    · rw [List.length_map];exact Nat.mul_le_mul_right _ hs
    · intro z hz;obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz;exact width v
  have e : store C [] {} xs=encodeTuple [[],[],words C xs,[],[]] := rfl
  constructor
  · rw [e];simp [GGM.length_encodeTuple',bankCap] at *;nlinarith
  · intro g;have hw := width g;rw [e];simp [GGM.length_encodeTuple',bankCap] at *;nlinarith

private theorem initialized {α σ τ β : Type} (d : PMF σ) (μ : PMF α) (mk : α → σ)
    (K : σ → PMF τ) (read : τ → β) (h : d=μ.map mk) :
    (d.bind K).map read=μ.bind fun a => (K (mk a)).map read := by rw [h,PMF.bind_map,PMF.map_bind];rfl

theorem session (C : Codec G Word) (R : BLSRecognition.Message C.group) (B m n w ell T : ℕ)
    (A : Machine 3) (x : Word) (U : PMF G) (power : G → G)
    (width : ∀ g,(C.group g).length ≤ w) (cap : bankCap A.time w ≤ B) :
    let O := ROMStatefulDriver.host (plan C R B m n w ell) w (oracle C U power)
    (target C R B m n w ell T A).runWith (oracle C U power) x {} =
      (bank U A.time).bind fun xs =>
        ((OPRFOneMoreTerminalTape.machine A T).runWith (fun q => O (q.1.castSucc,q.2)) x
          (store C [] {} xs,({challenges:=xs,solves:=0} : Ledger G))).map (fun r => (r.1,r.2.2)) := by
  intro O
  have fit (xs : List G) (h : xs.length≤A.time) := room C A.time w width xs h
  have fill := bankPrefix C R B m n w ell U power width [] [] [] [] A.time
    (fun xs h => ⟨(fit xs h).1.trans cap,fun v => ((fit xs h).2 v).trans cap⟩) A.time [] {} (by simp)
  change OPRFOneMorePrefetchDriver.calls O A.time (store C [] {} [],({} : Ledger G)) =
    (bank U A.time).map (fun xs => (store C [] {} ([]++xs),pad {} xs)) at fill
  have fill' : OPRFOneMorePrefetchDriver.calls O A.time (store C [] {} [],({} : Ledger G)) =
      (bank U A.time).map (fun xs => (store C [] {} xs,({challenges:=xs,solves:=0} : Ledger G))) := by
    simpa only [List.nil_append,pad] using fill
  exact (clocked C R B m n w ell T A x U power).trans
    (initialized _ _ _ _ _ fill')

end Foundations.OPRFOneMoreInitializedTarget
