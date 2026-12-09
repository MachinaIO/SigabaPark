import Definitions.Def_Foundations_SigChallengeIDJournalProjection
import Definitions.Def_Foundations_SigChallengeIDSigningRelay

/-! # Full signature identification execution against the primitive journal

The supplied challenger is the standard signature signing oracle. Prover
responses call it, verifier completions use the public verification machine,
and the retained output is the first accepted impersonation pair. The state
of the primitive challenger is exactly the journal tested by signature
freshness at the end of the complete identification execution.
-/
namespace Foundations.SigChallengeIDSignatureJournalGame
open SigabaNeo Cslib SigChallengeIDActiveCalls
open SigChallengeIDControlPorts (W)
open SigChallengeIDResponseJournal (Core reference erase)
open SigChallengeIDFinishPrimitive (Saved terminal)
open SigChallengeIDRespondPrimitive (History record eligible response)

theorem no_win (atk : ID.Attack) (n : ℕ) (sig : W → PMF W) (dec : W → W → PMF W) (req : W) (s : ID.GameState) :
    ∀ x ∈ (SigChallengeIDSession.handler atk n sig dec (2,req) s).support,x.2.won=s.won := by
  rw [SigChallengeIDRespondPrimitive.local_law]
  repeat' split
  all_goals intro x hx
  all_goals first
    | obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx;rfl
    | obtain rfl := (PMF.mem_support_pure_iff ..).1 hx;rfl

noncomputable def verify (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (vk c z : W) :=
  if (encodeTuple [ID.paramsWord p,vk,c,z]).length ≤
      cap p (Signature.paramsWord q) n (J.machine Signature.Alg.keyGen).time (J.machine Signature.Alg.sign).time then
    Signature.verify q J vk c z else PMF.pure []

noncomputable def host {ops : ℕ} (O : Fin ops × W → StateT History PMF W) (op : Fin ops)
    (n : ℕ) (dec : W → W → PMF W) (q : Fin 6 × W) (s : Core) : PMF (W × Core) :=
  if q.1=2 then (ProbOracleComp.runWith O (response op ID.Attack.active n q.2 s.1) s.2.2).map
    (fun x => (x.1.1,x.1.2,s.2.1,x.2))
  else if q.1=5 then (terminal dec q.2 s.1 s.2.1).map (fun x => (x.1,x.2.1,x.2.2,s.2.2))
  else (SigChallengeIDSession.handler ID.Attack.active n (fun _ => PMF.pure []) (fun _ _ => PMF.pure []) q s.1).map
    (fun r => (r.1,r.2,s.2))

theorem one (q : Signature.Params) (J : Impl Signature.sig) (sk : W) (n : ℕ) (hn : n∈q.msgLens)
    (dec : W → W → PMF W) (req : Fin 6 × W) (s : Core) :
    host (Signature.signOracle q J none sk) 0 n dec req s=
      reference ID.Attack.active n (Signature.sign q J sk) dec req s := by
  rcases req with ⟨i,w⟩
  unfold host
  dsimp only
  by_cases hp : i=2
  · subst i
    rw [if_pos rfl,SigChallengeIDRespondPrimitive.signature q J sk n hn w s.1 s.2.2 dec,PMF.map_comp]
    unfold reference
    apply Probability.PMF.map_congr_on_support
    intro x hx
    have win := no_win ID.Attack.active n (Signature.sign q J sk) dec w s.1 x hx
    simp [Function.comp_def,win,SigChallengeIDResponseJournal.eligibility,record]
    split <;> rfl
  · rw [if_neg hp]
    by_cases hv : i=5
    · subst i
      rw [if_pos rfl,SigChallengeIDFinishPrimitive.reference,PMF.map_comp]
      simp (config:={decide:=true}) [reference,SigChallengeIDSession.handler,SigChallengeIDSigningHistory.signing,
        Function.comp_def]
    · rw [if_neg hv,SigChallengeIDResponseJournal.other _ _ _ _ _ _ hp hv]

noncomputable def game (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (A : Machine ID.Attack.active.channels.length) :=
  (Signature.keyGen q J).bind fun k =>
    A.runWith (fun r => host (Signature.signOracle q J none k.2) 0 n (verify p q J n k.1)
      (ID.Attack.active.channels.get r.1,r.2))
      (encodeTuple [ID.paramsWord p,k.1]) ({},none,[])

theorem keyed (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) (hn : n∈q.msgLens)
    (k : W × W) (hk : k ∈ (Signature.keyGen q J).support) (A : Machine ID.Attack.active.channels.length) (input : W) :
    A.runWith (fun r => host (Signature.signOracle q J none k.2) 0 n (verify p q J n k.1)
      (ID.Attack.active.channels.get r.1,r.2)) input ({},none,[]) =
      (A.runWith (SigChallengeIDSigningHistory.handler p (signature p q J n) n ID.Attack.active k.1 k.2)
        input ((({} : MACChallengeIDTrace.Trace),none),[])).map (fun y => (y.1,erase y.2)) := by
  have eq : (fun (r : Fin ID.Attack.active.channels.length × W) =>
      host (Signature.signOracle q J none k.2) 0 n (verify p q J n k.1) (ID.Attack.active.channels.get r.1,r.2)) =
      (fun r => reference ID.Attack.active n (Signature.sign q J k.2) (verify p q J n k.1) (ID.Attack.active.channels.get r.1,r.2)) := by
    funext r s;exact one q J k.2 n hn _ _ s
  rw [eq]
  have sizes := SigChallengeID.sig_sizes q J k hk
  let G := (GlueP.wordMP (encodeTuple [Signature.paramsWord q])).andThenLin (J.machine Signature.Alg.keyGen)
  let S := J.machine Signature.Alg.sign
  let V := J.machine Signature.Alg.verify
  have hv : V.Deterministic := J.deterministic _ rfl
  apply SigChallengeIDJournalProjection.whole p _ _ rfl n k.1 k.2
  · exact SigChallengeIDJournalProjection.first p _ _ _ G S V hv k.2
  · exact fun t => fresh p _ _ _ G S V hv k.1 t
  · intro c
    rw [Signature.sign,Glue.out1_eq_map J Signature.Alg.sign rfl]
    exact (calls p _ _ _ G S V hv k.2 c [] sizes.2).1
  · intro c z
    simp only [verify,Signature.verify,Glue.out1_eq_map J Signature.Alg.verify rfl]
    exact (calls p _ _ _ G S V hv k.1 c z sizes.1).2

noncomputable def outcome (q : Signature.Params) (J : Impl Signature.sig) (vk : W)
    (s : Core) : PMF Signature.Outcome :=
  match s.2.1 with
  | none => PMF.pure (none,s.2.2,[])
  | some (c,z) => (Signature.verify q J vk c z).map fun b => (some (c,z),s.2.2,b)

noncomputable def forgery (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (A : Machine ID.Attack.active.channels.length) : PMF Signature.Outcome :=
  (Signature.keyGen q J).bind fun k =>
    (A.runWith (fun r => host (Signature.signOracle q J none k.2) 0 n (verify p q J n k.1)
      (ID.Attack.active.channels.get r.1,r.2)) (encodeTuple [ID.paramsWord p,k.1]) ({},none,[])).bind
      (fun r => outcome q J k.1 r.2)

theorem security (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (hn : n∈q.msgLens) (A : Machine ID.Attack.active.channels.length) :
    (ID.exp p (signature p q J n) ID.Attack.active A).toOuterMeasure {x | x.2.won=true} ≤
      (forgery p q J n A).toOuterMeasure {o | Signature.Wins q o} +
      (A.time.choose 2 : ℕ)*((1 : ENNReal)/2^n) := by
  classical
  apply (SigChallengeIDSigningHistory.sig_reduction p q J n hn A).trans
  apply add_le_add _ le_rfl
  unfold SigChallengeIDSigningHistory.terminal forgery
  rw [SigChallengeIDKeyedGames.sig_keys,PMF.toOuterMeasure_bind_apply]
  apply tsum_le_tsum
  intro k
  by_cases hk : k ∈ (Signature.keyGen q J).support
  · apply mul_le_mul' le_rfl
    rw [keyed p q J n hn k hk,PMF.bind_map,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_apply]
    apply tsum_le_tsum
    intro x
    rw [Set.indicator_apply]
    split
    · rename_i hx
      obtain ⟨c,z,hs,hv,hw⟩ := hx
      simp [erase,outcome,hs,hv,PMF.toOuterMeasure_pure_apply,hw,show ID.Attack.active.givesVk=true from rfl]
    · exact bot_le
  · simp [(PMF.apply_eq_zero_iff ..).2 hk]

end Foundations.SigChallengeIDSignatureJournalGame
