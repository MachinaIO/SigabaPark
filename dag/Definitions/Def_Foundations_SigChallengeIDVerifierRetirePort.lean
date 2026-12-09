import Definitions.Def_Foundations_SigChallengeIDVerifierRetire

/-! # A bounded native retirement port for verifier continuations

The output is the actual pre-close challenge and phase or an empty rejection.
The state is the serialized game table after exactly the requested retirement.
-/
namespace Foundations.SigChallengeIDVerifierRetirePort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM GlueP GGMHM
open SigChallengeIDControlPorts (W)
open SigChallengeIDVerifierJournal (Row row journal)
open SigChallengeIDJournalFrame (outer)
open SigChallengeIDVerifierRetire

def transition (xs : List Row) (idx : W) : W × List Row :=
  match ID.decodeIndex idx with
  | none => ([],xs)
  | some i => match xs.getD i none with
    | none => ([],xs)
    | some v => (row (some v),xs.set i none)

theorem indexed (xs : List Row) (i : ℕ) (old pre : W) :
    answer old pre (unary i) xs =
      match xs.getD i none with
      | none => ([],old)
      | some v => (row (some v),pre++(xs.set i none).flatMap row) := by
  induction i generalizing pre xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs => cases x <;> rfl
  | succ i ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      change answer old (pre++row x) (unary i) xs=_
      rw [ih];simp only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ,List.set_cons_succ]
      split <;> simp [List.append_assoc]

theorem malformed (idx old pre : W) (xs : List Row) (h : idx≠unary idx.length) :
    answer old pre idx xs=([],old) := by
  induction idx generalizing xs pre with
  | nil => exact False.elim (h rfl)
  | cons b idx ih =>
    cases b
    · cases xs <;> rfl
    · cases xs with
      | nil => rfl
      | cons x xs => exact ih _ _ (fun he => h (by simp [unary,List.replicate_succ] at he ⊢;exact he))

theorem exact_run (n B : ℕ) (idx : W) (xs : List Row) (h : good n xs) (hi : idx.length≤B) (ht : (journal xs).length≤B) :
    (program n B).run (outer idx [] (journal xs))=outer idx (transition xs idx).1 (journal (transition xs idx).2) := by
  rw [law _ _ _ _ h hi ht]
  unfold transition ID.decodeIndex
  by_cases eq : idx=unary idx.length
  · simp only [if_pos eq]
    have hh := indexed xs idx.length (journal xs) (Turing.MultiTapeTM.frame (unary xs.length))
    rw [←eq] at hh
    rw [hh]
    split <;> simp [journal]
  · simp [eq,malformed _ _ _ _ eq]

theorem flags (n B : ℕ) : (program n B).LoopFree ∧ (program n B).CoinFree := by
  have f := cf_mvL (5:Fin 12) 4 (width n)
  have g := cf_mvL (5:Fin 12) 4 1
  have a := cf_mvL (1:Fin 12) 4 (width n)
  have b := coinFree_appendP (2:Fin 12) 4 B
  have d := cf_rdN (6:Fin 12) 4 7 (B+1)
  have e := cf_frmN (5:Fin 12) 6 B
  have sc (k : ℕ) : (scan n B k).LoopFree ∧ (scan n B k).CoinFree := by
    induction k with
    | zero =>
      constructor
      · simp [scan,claimP,Prog.nop,LoopFree,lf_mvL,loopFree_appendP]
      · simp only [CoinFree] at *;simp [scan,claimP,Prog.nop,coinFreeB, *]
    | succ k ih =>
      constructor
      · simp [scan,claimP,moveP,Prog.nop,LoopFree,lf_mvL,loopFree_appendP,ih.1]
      · have c := ih.2;simp only [CoinFree] at *;simp [scan,claimP,moveP,Prog.nop,coinFreeB, *]
  constructor
  · simp [program,start,clean,LoopFree,lf_rdN,lf_frmN,(sc B).1]
  · have c := (sc B).2;simp only [CoinFree] at *;simp [program,start,clean,coinFreeB, *]

theorem size (n B : ℕ) : (program n B).pcount≤(B+2)*(12*n+20*B+80) := by
  have sc (k : ℕ) : (scan n B k).pcount ≤ (k+1)*(12*n+2*B+40) := by
    induction k with
    | zero => simp [scan,claimP,Prog.nop,pcount,pcount_mvL,pcount_appendP,width];omega
    | succ k ih =>
      simp only [scan,claimP,moveP,Prog.nop,pcount,pcount_mvL,pcount_appendP,width]
      rw [Nat.succ_mul (k+1)];omega
  have h := sc B
  simp [program,start,clean,pcount,pcount_rdN,pcount_frmN]
  nlinarith

noncomputable def port (ops n B : ℕ) : Relay.FwdRoutine 12 ops :=
  let P := program n B
  fwdF (liftOps (ops':=ops) (XProg.prog P).compile) (RejectionForward.work P.pcount B)

theorem forwards {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (n B : ℕ)
    (idx : W) (xs : List Row) (h : good n xs) (hi : idx.length≤B) (ht : (journal xs).length≤B) :
    Relay.FwdRuns O (port ops n B) (outer idx [] (journal xs))
      (fun u => PMF.pure (outer idx (transition xs idx).1 (journal (transition xs idx).2),u)) := by
  let P := program n B
  let v := outer idx [] (journal xs)
  have fit : Fits v (fun _ => B) := by intro i;fin_cases i <;> simp_all [v,outer,Inline.layout]
  have hh := SRuns.lift (ops':=ops) (srunsProg (.prog P) (wf_of_lf _ (flags n B).1) (fun _ => B))
  have cert := hh.mono (show (XProg.prog P).timeBoundT (fun _ => B)≤RejectionForward.work P.pcount B from
    timeBoundT_le_pcount P (flags n B).1 _ (fun _ => le_refl B)) (P':=fun x => x=v) (fun _ e => e ▸ fit)
  simpa only [port,XProg.denote,ProbOracleComp.runWith_sample,denote_eq_run_of_coinFree _ (flags n B).2,
    P,v,exact_run n B idx xs h hi ht,ProbComp.eval_pure,PMF.pure_map] using fwdRuns_of_sruns O _ _ cert v rfl

theorem cost (ops n B : ℕ) :
    let count := (B+2)*(12*n+20*B+80)
    (port ops n B).time≤RejectionForward.work count B ∧ Fintype.card (port ops n B).State≤60*count := by
  intro count
  have sz : (program n B).pcount≤count := size n B
  refine ⟨Nat.mul_le_mul sz (by dsimp [count] at *;omega),?_⟩
  rw [port,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  exact (DHM.size_le_of_loopFree (flags n B).1).trans (Nat.mul_le_mul_left _ sz)

end Foundations.SigChallengeIDVerifierRetirePort
