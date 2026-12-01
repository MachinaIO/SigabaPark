import Definitions.Def_Foundations_OPRFOneMoreSerialCoupling

/-! # Success of the fully serialized two-channel one-more target
All ports, including terminal export, are taken from the compiled physical target.
Public workspace is quadratic in a common bound on source time and word widths.
The final copy clock covers the installed readout tape even on malformed states. -/
namespace Foundations.OPRFOneMoreSerializedSuccess
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreTargetDriver
open OPRFOneMoreSerialSpace OPRFOneMoreSerialCoupling OPRFOneMoreCacheCapacity
open OPRFOneMorePreload OPRFOneMoreNativePorts OPRFOneMoreBankExecution OPRFOneMoreBankScore OPRFOneMoreOutputTape
variable {G : Type} [DecidableEq G]

noncomputable def copySize (C : Codec G Word) (R : BLSRecognition.Message C.group) (K w ell : ℕ) :=
  (ROMStatefulDriver.headM (plan C R (capacity K) K (limit K) w ell) 3).cost

private theorem replyWidth {σ : Type} (F : ROMStatefulDriver.Plan 5 2) (L : ℕ)
    (O : Fin 2 × Word → StateT σ PMF Word) (i : Fin 5) (tag : (F i).channel=none)
    (q : Word) (s : Word × σ) (r : Word × Word × σ) (hr : r∈(ROMStatefulDriver.host F L O (i,q) s).support) :
    r.1.length≤(ROMStatefulDriver.headM F i).cost := by
  simp only [ROMStatefulDriver.host,tag,PMF.mem_support_map_iff] at hr
  obtain ⟨z,hz,rfl⟩ := hr
  exact (ROMStatefulDriver.sizes _ _ _ hz).1

private theorem bankScore (C : Codec G Word) (U : PMF G) (power : G → G) (V : PMF Word)
    (fallback : G) (w : ℕ) (width : ∀ v,(C.group v).length≤w) (A : Machine 3) (x : Word) :
    ((bank U A.time).bind fun xs => (A.runWith (OPRFOneMoreStateDriver.host C V power fallback) x
      ({},xs,⟨xs,0⟩)).map (fun r => targetWin power (OPRFOneMoreStateDriver.finish r.2))) =
      (A.runWith (OPRFOneMoreTapeView.host C U V power) x ({},0)).map (fun r => sourceWin power r.2) := by
  have e := OPRFOneMoreStateDriver.win C U V power fallback w width A x
  rw [joint C U power w A.time width {},PMF.bind_map] at e
  refine Eq.trans ?_ e
  apply Probability.PMF.bind_congr_on_support
  intro xs hx
  simp only [Function.comp_apply]
  rw [←count U A.time xs hx,OPRFOneMoreBankScore.parse]
  rfl

private theorem exported {σ : Type} (A : Machine 3) (T : ℕ)
    (J : Fin 5 × Word → StateT σ PMF Word) (x : Word) (s : σ)
    (bound : ∀ q st r,r∈(J (3,q) st).support → r.1.length≤limit T) :
    (OPRFOneMoreTerminalTape.machine A T).runWith (fun q => J (q.1.castSucc,q.2)) x s =
      (A.runWith (fun q => J (q.1.castSucc.castSucc,q.2)) x s).bind (fun r => J (3,r.1) r.2) := by
  rw [OPRFOneMoreTerminalTape.machine,OutQ.runWith_outQuery _ _ _ _ _ (ThresholdOracleClock.halts _ _ _ _) bound,ThresholdOracleClock.law]
  rfl

set_option maxHeartbeats 1200000 in
private theorem runBank (C : Codec G Word) (R : BLSRecognition.Message C.group)
    (U : PMF G) (power : G → G) (fallback : G) (K w ell : ℕ) (A : Machine 3)
    (width : ∀ v,(C.group v).length=w) (hw : w≤K) (he : ell≤K) (ha : A.time≤K)
    (digest : ∀ y,C.digest y=y) (x : Word) (xs : List G) (count : xs.length=A.time) :
    let J := ROMStatefulDriver.host (plan C R (capacity K) K (limit K) w ell) w (oracle C U power)
    let f : Frame G := ⟨[],{},xs,⟨xs,0⟩⟩
    ((OPRFOneMoreTerminalTape.machine A (copySize C R K w ell)).runWith (fun q => J (q.1.castSucc,q.2)) x (raw C f)).map
      (fun r => OPRFOneMoreSerialInvariant.bit C power r.1 r.2.2) =
    (A.runWith (OPRFOneMoreStateDriver.host C (uniformWord ell) power fallback) x (typed f)).map
      (fun r => targetWin power (OPRFOneMoreStateDriver.finish r.2)) := by
  intro J f
  have bound (q : Word) (s : Word × Ledger G) (r : Word × Word × Ledger G)
      (hr : r∈(J (3,q) s).support) : r.1.length≤limit (copySize C R K w ell) := by
    have h : r.1.length≤copySize C R K w ell := by
      apply replyWidth (plan C R (capacity K) K (limit K) w ell) w (oracle C U power) 3 rfl q s r
      exact hr
    exact h.trans (by unfold limit;nlinarith)
  rw [exported A _ J x _ bound,PMF.map_bind]
  let read := fun q (st : Word × Ledger G) => (J (3,q) st).map (fun r => OPRFOneMoreSerialInvariant.bit C power r.1 r.2.2)
  let score' := fun (_ : Word) (st : OPRFOneMoreStateDriver.Private G Word) => PMF.pure (targetWin power (OPRFOneMoreStateDriver.finish st))
  have done (t : ℕ) (z : Frame G) (q : Word) (h : Fits C K t z) (hq : q.length≤K) :
      read q (raw C z)=score' q (typed z) := by
    obtain ⟨_,_,room⟩ := space C K t z h (fun v => (width v).le.trans hw)
    have e := OPRFOneMoreTargetHash.readout C R (capacity K) K (limit K) w ell U power z.tab z.cache z.bank q z.ledger (room q hq).1
    change ROMStatefulDriver.host _ w _ (3,q) (OPRFOneMoreDriverPorts.store C z.tab z.cache z.bank,z.ledger)=_ at e
    have e' : J (3,q) (OPRFOneMoreSerialSpace.raw C z)=_ := e
    simp only [read,e',PMF.pure_map,score',OPRFOneMoreSerialInvariant.bit,reads]
    rfl
  have replay := ROMReachableReplay.session A x _ _ (raw C) typed (Fits C K) K
    (coupling C R U power fallback K w ell width hw he digest) read score' done f
    (OPRFOneMoreSerialSpace.initial C K A.time xs count ha) ha
  exact replay.trans (PMF.bind_pure_comp ..)

theorem success (C : Codec G Word) (R : BLSRecognition.Message C.group) (U : PMF G)
    (power : G → G) (fallback : G) (K w ell : ℕ) (A : Machine 3) (x : Word)
    (width : ∀ v,(C.group v).length=w) (hw : w≤K) (he : ell≤K) (ha : A.time≤K) (digest : ∀ y,C.digest y=y) :
    ((target C R (capacity K) K (limit K) w ell (copySize C R K w ell) A).runWith (oracle C U power) x {}).map
      (fun r => OPRFOneMoreSerialInvariant.bit C power r.1 r.2) =
    (A.runWith (OPRFOneMoreTapeView.host C U (uniformWord ell) power) x ({},0)).map (fun r => sourceWin power r.2) := by
  have cap : OPRFOneMoreInitializedTarget.bankCap A.time w≤capacity K := by
    unfold OPRFOneMoreInitializedTarget.bankCap capacity limit
    have h := Nat.mul_le_mul (Nat.succ_le_succ ha) (Nat.succ_le_succ hw)
    nlinarith
  have init := OPRFOneMoreInitializedTarget.session C R (capacity K) K (limit K) w ell (copySize C R K w ell) A x U power (fun g => (width g).le) cap
  rw [init,PMF.map_bind]
  refine Eq.trans ?_ (bankScore C U power (uniformWord ell) fallback w (fun g => (width g).le) A x)
  apply Probability.PMF.bind_congr_on_support
  intro xs hx
  rw [PMF.map_comp]
  exact runBank C R U power fallback K w ell A width hw he ha digest x xs (count U A.time xs hx)

end Foundations.OPRFOneMoreSerializedSuccess
