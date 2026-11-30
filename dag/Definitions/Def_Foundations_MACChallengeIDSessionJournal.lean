import Definitions.Def_Foundations_SigChallengeIDSignatureJournalGame

/-! # Weak-active sessions with the MAC verification challenger
The state includes the primitive's signing history and persistent win bit.
Both response and finish run their actual oracle computations. Erasing the
win bit recovers the instrumented identification experiment.
-/
namespace Foundations.MACChallengeIDSessionJournal
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDResponseJournal (Core reference)
open SigChallengeIDRespondPrimitive (History response eligible record)
open SigChallengeIDFinishPrimitive (entry done)

abbrev State := Core × Bool
abbrev atk := ID.Attack.weakActive

noncomputable def host (p : ID.Params) (keyLen B n : ℕ)
    (O : Fin 2 × W → StateT (History × Bool) PMF W) (q : Fin 6 × W) (s : State) : PMF (W × State) :=
  if q.1=2 then (ProbOracleComp.runWith O (response MAC.signOp atk n q.2 s.1.1) (s.1.2.2,s.2)).map
    fun x => (x.1.1,(x.1.2,s.1.2.1,x.2.1),x.2.2)
  else if q.1=5 then (ProbOracleComp.runWith O (SigChallengeIDFinishPrimitive.mac p keyLen B
    s.1.2.2 q.2 s.1.1 s.1.2.1) (s.1.2.2,s.2)).map fun x => (x.1.1,(x.1.2.1,x.1.2.2,x.2.1),x.2.2)
  else (SigChallengeIDSession.handler atk n (fun _ => PMF.pure []) (fun _ _ => PMF.pure []) q s.1.1).map
    fun x => (x.1,(x.2,s.1.2),s.2)

def valid (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (k : W) (s : Core) : Prop :=
  SigChallengeIDSessionInvariant.valid n s.1 ∧ ∀ r ∈ s.2.2,r.2∈(MAC.sign q J k r.1).support

theorem one (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (corr : MAC.Correct q J)
    (n : ℕ) (hn : n∈q.msgLens) (k : W) (hk : k.length=q.keyLen)
    (op : Fin 6 × W) (s : State) (hs : valid q J n k s.1) :
    let B := SigChallengeIDActiveCalls.cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
    reference atk n (MAC.sign q J k) (ID.verify2 p (SigChallengeIDActiveCalls.mac p q J n) k) op s.1 =
      (host p q.keyLen B n (MAC.vqOracle q J k) op s).map (fun x => (x.1,x.2.1)) := by
  intro B
  let dec := ID.verify2 p (SigChallengeIDActiveCalls.mac p q J n) k
  rcases op with ⟨i,w⟩
  unfold host
  dsimp only
  by_cases hp : i=2
  · subst i
    rw [if_pos rfl,SigChallengeIDRespondPrimitive.mac q J k n hn w s.1.1 s.1.2.2 s.2 dec,PMF.map_comp,PMF.map_comp]
    unfold reference
    apply Probability.PMF.map_congr_on_support
    intro x hx
    have win := SigChallengeIDSignatureJournalGame.no_win atk n (MAC.sign q J k) dec w s.1.1 x hx
    simp [Function.comp_def,win,SigChallengeIDResponseJournal.eligibility,record]
    split <;> rfl
  · rw [if_neg hp]
    by_cases hv : i=5
    · subst i
      rw [if_pos rfl,SigChallengeIDFinishPrimitive.mac_law p q J corr n hn k hk w s.1.1 hs.1 s.1.2.1 s.1.2.2 hs.2 s.2]
      have eq := SigChallengeIDFinishPrimitive.reference dec w s.1.1 s.1.2.1
      simp only [reference,SigChallengeIDSession.handler] 
      simp (config:={decide:=true}) only [SigChallengeIDSigningHistory.signing,ite_false,false_and]
      have he := congrArg (PMF.map (fun x : W × ID.GameState × SigChallengeIDFinishPrimitive.Saved =>
        (x.1,x.2.1,x.2.2,s.1.2.2))) eq
      rw [PMF.map_comp] at he
      simp only [ite_true]
      simp only [Function.comp_def] at he
      unfold SigChallengeIDFinishPrimitive.terminal at he
      rw [←he]
      split <;> simp [PMF.map_comp,Function.comp_def,dec]
    · rw [if_neg hv,SigChallengeIDResponseJournal.other _ _ _ _ _ _ hp hv,PMF.map_comp]
      rfl

theorem stored_step (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) (k : W) (dec : W → W → PMF W)
    (op : Fin 6 × W) (s : Core) (hs : valid q J n k s) :
    ∀ y ∈ (reference atk n (MAC.sign q J k) dec op s).support, valid q J n k y.2 := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  refine ⟨SigChallengeIDSessionInvariant.preserved atk n _ dec op s.1 hs.1 x hx,?_⟩
  intro r hr
  change r ∈ (if SigChallengeIDSigningHistory.signing atk n op.1 op.2 s.1 then _ else s.2.2) at hr
  split at hr
  · rename_i h
    rcases List.mem_append.mp hr with old|last
    · exact hs.2 _ old
    · have er := List.mem_singleton.mp last
      subst r
      rcases op with ⟨i,w⟩
      have hi : i=2 := by
        unfold SigChallengeIDSigningHistory.signing at h
        split at h <;> simp_all
      subst i
      have el := SigChallengeIDResponseJournal.eligibility atk n w s.1
      rw [if_pos h] at el
      rw [SigChallengeIDRespondPrimitive.local_law] at hx
      unfold eligible at el
      split at el
      · rename_i on
        rw [if_pos on] at hx
        cases e : SigChallengeIDRespondPrimitive.slot w s.1 with
        | none => simp [e] at el
        | some v =>
          rcases v with ⟨j,c⟩
          by_cases hc : c.length=n
          · simp [e,hc] at el
            simp only [e,hc,ite_true] at hx
            obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
            simpa [←el] using hz
          · simp [e,hc] at el
      · contradiction
  · exact hs.2 _ hr

theorem keyed (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (corr : MAC.Correct q J)
    (n : ℕ) (hn : n∈q.msgLens) (k : W) (hk : k.length=q.keyLen)
    (A : Machine atk.channels.length) (input : W) :
    let B := SigChallengeIDActiveCalls.cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
    (A.runWith (fun r => host p q.keyLen B n (MAC.vqOracle q J k) (atk.channels.get r.1,r.2))
      input ((({} : ID.GameState),none,[]),false)).map (fun y => (y.1,y.2.1)) =
      (A.runWith (SigChallengeIDSigningHistory.handler p (SigChallengeIDActiveCalls.mac p q J n) n atk k k)
        input ((({} : MACChallengeIDTrace.Trace),none),[])).map (fun y => (y.1,SigChallengeIDResponseJournal.erase y.2)) := by
  intro B
  let I := SigChallengeIDActiveCalls.mac p q J n
  let dec := ID.verify2 p I k
  let H (r : Fin atk.channels.length × W) := host p q.keyLen B n (MAC.vqOracle q J k) (atk.channels.get r.1,r.2)
  let R (r : Fin atk.channels.length × W) := reference atk n (MAC.sign q J k) dec (atk.channels.get r.1,r.2)
  let start : State := (({},none,[]),false)
  have eq (r : Fin atk.channels.length × W) (s : State) (hs : valid q J n k s.1) :
      R r s.1=(H r s).map (fun x => (x.1,x.2.1)) := one p q J corr n hn k hk _ s hs
  have proj := SchnorrID.runWith_stateMap_inv H R Prod.fst (fun s => valid q J n k s.1) eq (by
    intro r s hs y hy
    have supp : (y.1,y.2.1)∈(R r s.1).support := by
      rw [eq r s hs];exact (PMF.mem_support_map_iff ..).2 ⟨y,hy,rfl⟩
    exact stored_step q J n k dec _ s.1 hs _ supp)
    (A.machine.runOracle A.time input) start (show valid q J n k start.1 from
      ⟨SigChallengeIDSessionInvariant.initial n,by simp [start]⟩)
  refine proj.symm.trans ?_
  let G := PasswordMoves.draw p q.keyLen
  let S := J.machine MAC.Alg.sign
  let V := J.machine MAC.Alg.verify
  have hv : V.Deterministic := J.deterministic _ rfl
  apply SigChallengeIDJournalProjection.whole p I atk rfl n k k (MAC.sign q J k) dec
  · exact SigChallengeIDJournalProjection.first p _ _ _ G S V hv k
  · exact fun t => SigChallengeIDActiveCalls.fresh p _ _ _ G S V hv k t
  · intro c
    rw [MAC.sign,Glue.out1_eq_map J MAC.Alg.sign rfl]
    exact (SigChallengeIDActiveCalls.calls p _ _ _ G S V hv k c [] hk.le).1
  · intro c z;rfl

noncomputable def submit (O : Fin 2 × W → StateT (History × Bool) PMF W) (s : State) : PMF Bool :=
  match s.1.2.1 with
  | none => PMF.pure s.2
  | some (c,z) => (O (MAC.verifyOp,encodeTuple [c,z]) (s.1.2.2,s.2)).map fun x => x.2.2

theorem accepted (q : MAC.Params) (J : Impl MAC.sig) (k : W) (s : State) (c z : W)
    (save : s.1.2.1=some (c,z))
    (yes : MAC.forgeryWins q J k s.1.2.2 (encodeTuple [c,z])=PMF.pure true) :
    submit (MAC.vqOracle q J k) s=PMF.pure true := by
  have parse := CPACipher.decodeArgs_encodeTuple [c,z]
  change decodeArgs 2 (encodeTuple [c,z])=some [c,z] at parse
  simp only [MAC.forgeryWins,parse] at yes
  split at yes
  · rename_i h
    simp (config:={decide:=true}) [submit,save,MAC.vqOracle,MAC.verifyOp,MAC.signOp,parse,h,yes]
  · have h := congrArg (fun μ : PMF Bool => μ true) yes
    simp at h

noncomputable def run (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ)
    (A : Machine atk.channels.length) (k : W) : PMF Bool :=
  let B := SigChallengeIDActiveCalls.cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
  let O := MAC.vqOracle q J k
  (A.runWith (fun r => host p q.keyLen B n O (atk.channels.get r.1,r.2))
    (encodeTuple [ID.paramsWord p,[]]) ((({} : ID.GameState),none,[]),false)).bind fun y => submit O y.2

theorem security (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (corr : MAC.Correct q J)
    (n : ℕ) (hn : n∈q.msgLens) (A : Machine atk.channels.length) :
    (ID.exp p (SigChallengeIDActiveCalls.mac p q J n) atk A).toOuterMeasure {x | x.2.won=true} ≤
      ((uniformWord q.keyLen).bind (run p q J n A)).toOuterMeasure {b | b=true} +
      (A.time.choose 2 : ℕ)*((1 : ENNReal)/2^n) := by
  classical
  let I := SigChallengeIDActiveCalls.mac p q J n
  have keys : (ID.gen p I).bind (fun k => run p q J n A k.1)=(uniformWord q.keyLen).bind (run p q J n A) := by
    rw [SigChallengeIDKeyedGames.mac_keys,PMF.bind_map]
    rfl
  rw [←keys]
  apply (SigChallengeIDSigningHistory.mac_reduction p q J n hn A).trans
  apply add_le_add _ le_rfl
  unfold SigChallengeIDSigningHistory.terminal
  rw [PMF.toOuterMeasure_bind_apply]
  apply tsum_le_tsum
  intro pair
  by_cases hpair : pair∈(ID.gen p I).support
  · apply mul_le_mul' le_rfl
    rw [SigChallengeIDKeyedGames.mac_keys,PMF.mem_support_map_iff] at hpair
    obtain ⟨k,hk,rfl⟩ := hpair
    let E : Set (W × Core) := {y | ∃ c z, y.2.2.1=some (c,z) ∧
      MAC.forgeryWins q J k y.2.2.2 (encodeTuple [c,z])=PMF.pure true}
    have e := congrArg (fun μ : PMF (W × Core) => μ.toOuterMeasure E)
      (keyed p q J corr n hn k (BitString.length_of_mem_support_uniformList hk) A (encodeTuple [ID.paramsWord p,[]]))
    simp only [PMF.toOuterMeasure_map_apply] at e
    refine e.symm.le.trans ?_
    unfold run
    rw [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_apply]
    apply tsum_le_tsum
    intro y
    rw [Set.indicator_apply]
    split
    · rename_i hy
      obtain ⟨c,z,hs,hw⟩ := hy
      dsimp only at *
      rw [accepted q J k y.2 c z hs hw]
      simp [PMF.toOuterMeasure_pure_apply]
    · exact bot_le
  · have hz := (PMF.apply_eq_zero_iff ..).2 hpair
    change (ID.gen p I) pair * _ ≤ (ID.gen p I) pair * _
    simp [hz]

/-- The local state and the private challenger state are separate. The local
history is derived solely from the request and the answer returned to it. -/
noncomputable def separate (p : ID.Params) (keyLen B n : ℕ)
    (O : Fin 2 × W → StateT (History × Bool) PMF W) (op : Fin 6 × W)
    (s : Core × (History × Bool)) : PMF (W × Core × (History × Bool)) :=
  if op.1=2 then (ProbOracleComp.runWith O (response MAC.signOp atk n op.2 s.1.1) s.2).map
    fun x => (x.1.1,(x.1.2,s.1.2.1,record s.1.2.2 (eligible atk n op.2 s.1.1) x.1.1),x.2)
  else if op.1=5 then (ProbOracleComp.runWith O (SigChallengeIDFinishPrimitive.mac p keyLen B
    s.1.2.2 op.2 s.1.1 s.1.2.1) s.2).map fun x => (x.1.1,(x.1.2.1,x.1.2.2,s.1.2.2),x.2)
  else (SigChallengeIDSession.handler atk n (fun _ => PMF.pure []) (fun _ _ => PMF.pure []) op s.1.1).map
    fun x => (x.1,(x.2,s.1.2),s.2)

def mirror (s : State) : Core × (History × Bool) := (s.1,s.1.2.2,s.2)

theorem mirror_step (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (corr : MAC.Correct q J)
    (n : ℕ) (hn : n∈q.msgLens) (k : W) (hk : k.length=q.keyLen)
    (op : Fin 6 × W) (s : State) (hs : valid q J n k s.1) :
    let B := SigChallengeIDActiveCalls.cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
    separate p q.keyLen B n (MAC.vqOracle q J k) op (mirror s) =
      (host p q.keyLen B n (MAC.vqOracle q J k) op s).map (fun x => (x.1,mirror x.2)) := by
  intro B
  unfold host separate mirror
  rcases op with ⟨i,w⟩
  dsimp only
  by_cases hp : i=2
  · subst i
    simp only [ite_true,if_pos rfl,SigChallengeIDRespondPrimitive.mac q J k n hn w s.1.1 s.1.2.2 s.2
      (fun _ _ => PMF.pure []),PMF.map_comp,Function.comp_def]
  · rw [if_neg hp,if_neg hp]
    by_cases hv : i=5
    · subst i
      simp only [ite_true,if_pos rfl]
      rw [SigChallengeIDFinishPrimitive.mac_law p q J corr n hn k hk w s.1.1 hs.1 s.1.2.1 s.1.2.2 hs.2 s.2]
      split <;> simp [PMF.map_comp,Function.comp_def]
    · simp only [if_neg hv,PMF.map_comp,Function.comp_def]

noncomputable def separateRun (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ)
    (A : Machine atk.channels.length) (k : W) : PMF Bool :=
  let B := SigChallengeIDActiveCalls.cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
  let O := MAC.vqOracle q J k
  (A.runWith (fun r => separate p q.keyLen B n O (atk.channels.get r.1,r.2))
    (encodeTuple [ID.paramsWord p,[]]) ((({} : ID.GameState),none,[]),([],false))).bind fun y =>
    match y.2.1.2.1 with
    | none => PMF.pure y.2.2.2
    | some (c,z) => (O (MAC.verifyOp,encodeTuple [c,z]) y.2.2).map fun x => x.2.2

theorem private_history (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (corr : MAC.Correct q J)
    (n : ℕ) (hn : n∈q.msgLens) (A : Machine atk.channels.length) (k : W) (hk : k.length=q.keyLen) :
    separateRun p q J n A k=run p q J n A k := by
  let B := SigChallengeIDActiveCalls.cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
  let O := MAC.vqOracle q J k
  let dec := ID.verify2 p (SigChallengeIDActiveCalls.mac p q J n) k
  let H (r : Fin atk.channels.length × W) := host p q.keyLen B n O (atk.channels.get r.1,r.2)
  let S (r : Fin atk.channels.length × W) := separate p q.keyLen B n O (atk.channels.get r.1,r.2)
  let start : State := (({},none,[]),false)
  let input := encodeTuple [ID.paramsWord p,[]]
  have eq : A.runWith S input (mirror start)=(A.runWith H input start).map (fun r => (r.1,mirror r.2)) := by
    apply SchnorrID.runWith_stateMap_inv H S mirror (fun s => valid q J n k s.1) _ _
      (A.machine.runOracle A.time input) start ⟨SigChallengeIDSessionInvariant.initial n,by simp [start]⟩
    · intro r s hs;exact mirror_step p q J corr n hn k hk _ s hs
    · intro r s hs y hy
      have supp : (y.1,y.2.1)∈(reference atk n (MAC.sign q J k) dec (atk.channels.get r.1,r.2) s.1).support := by
        rw [one p q J corr n hn k hk _ s hs];exact (PMF.mem_support_map_iff ..).2 ⟨y,hy,rfl⟩
      exact stored_step q J n k dec _ s.1 hs _ supp
  unfold separateRun run
  change (A.runWith S input (mirror start)).bind _ = _
  rw [eq,PMF.bind_map]
  rfl

theorem separate_security (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (corr : MAC.Correct q J)
    (n : ℕ) (hn : n∈q.msgLens) (A : Machine atk.channels.length) :
    (ID.exp p (SigChallengeIDActiveCalls.mac p q J n) atk A).toOuterMeasure {x | x.2.won=true} ≤
      ((uniformWord q.keyLen).bind (separateRun p q J n A)).toOuterMeasure {b | b=true} +
      (A.time.choose 2 : ℕ)*((1 : ENNReal)/2^n) := by
  have h : (uniformWord q.keyLen).bind (separateRun p q J n A) = (uniformWord q.keyLen).bind (run p q J n A) := by
    apply Probability.PMF.bind_congr_on_support
    intro k hk
    exact private_history p q J corr n hn A k (BitString.length_of_mem_support_uniformList hk)
  rw [h];exact security p q J corr n hn A

end Foundations.MACChallengeIDSessionJournal
