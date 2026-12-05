import Definitions.Def_Foundations_SigChallengeIDSessionClock

/-! # Both opening channels on the same twelve-tape host

For active signatures and weak-active MACs the prover and verifier opening
routines act on exactly the same serialization. All buffer bounds follow
from the incoming tape bound and the challenge length. Both circuits charge
their explicit descriptions and execution budgets.
-/
namespace Foundations.SigChallengeIDSharedOpenPorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open SigChallengeIDControlPorts (W)
open SigChallengeIDVerifierOpenPort (active packet)
open SigChallengeIDSessionInvariant (valid)
open SigChallengeIDJournalFrame (outer)
open SigChallengeIDJournalAllocate (emb inject)
open SigChallengeIDSlotOpening (bank)
def bound (n T : ℕ) := T+2*n+6

theorem inputs (n T : ℕ) (vk saved : W) (s : ID.GameState) (ht : (packet vk saved s).length≤T) :
    vk.length≤bound n T ∧ saved.length≤bound n T ∧ s.provers.length≤bound n T ∧
      s.verifiers.length≤bound n T ∧ (SigChallengeIDVerifierJournal.journal s.verifiers).length+2*n+6≤bound n T := by
  have j : s.verifiers.length≤(SigChallengeIDVerifierJournal.journal s.verifiers).length := by
    simp [SigChallengeIDVerifierJournal.journal,unary];omega
  simp [packet,SigChallengeIDJournalFrame.word,SigChallengeIDControlPorts.pack,SigChallengeIDSlotOpening.bits] at ht
  unfold bound;omega

theorem restricted (q a st : W) : outer q a st ∘ emb=bank q a st := by
  funext i;fin_cases i <;> rfl

theorem lift_run (P : Prog 6) (q a st a' st' : W) (eq : P.run (bank q a st)=bank q a' st') :
    (P.map emb).run (outer q a st)=outer q a' st' := by
  rw [run_map inject,restricted,eq]
  funext i
  by_cases hi : i.val<6
  · let k : Fin 6 := ⟨i.val,hi⟩
    have he : i=emb k := rfl
    rw [he,inject.extend_apply]
    exact congrFun (restricted q a' st').symm k
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨k,rfl⟩;exact hi k.isLt)]
    fin_cases i <;> first | rfl | exact False.elim (hi (by decide))

def proverP (B : ℕ) := (SigChallengeIDProverOpenPort.program B).map emb
noncomputable def prover (ops T : ℕ) : Relay.FwdRoutine 12 ops :=
  let P := proverP T
  fwdF (liftOps (ops':=ops) (XProg.prog P).compile) (RejectionForward.work P.pcount T)

theorem prover_shape (T : ℕ) : (proverP T).LoopFree ∧ (proverP T).CoinFree :=
  ⟨(SigChallengeIDJournalAllocate.lf_map _).2 (SigChallengeIDProverOpenPort.shape T).1,
    (SigChallengeIDJournalAllocate.cf_map _).trans (SigChallengeIDProverOpenPort.shape T).2⟩

theorem prover_cost (ops T : ℕ) :
    let count := 40*(T+2)
    (prover ops T).time≤RejectionForward.work count T ∧ Fintype.card (prover ops T).State≤60*count := by
  intro count
  have size : (proverP T).pcount≤count := by
    simpa [proverP,SigChallengeIDJournalAllocate.size_map,count] using SigChallengeIDProverOpenPort.size T
  refine ⟨Nat.mul_le_mul size (by dsimp [count] at *;omega),?_⟩
  rw [prover,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  exact (DHM.size_le_of_loopFree (prover_shape T).1).trans (Nat.mul_le_mul_left _ size)

theorem prover_run {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W)
    (weak : Bool) (n T : ℕ) (q vk saved : W) (s : ID.GameState) (sig : W → PMF W) (dec : W → W → PMF W)
    (hq : q.length≤T) (ht : (packet vk saved s).length≤T) :
    Relay.FwdRuns O (prover ops T) (outer q [] (packet vk saved s))
      (fun u => (SigChallengeIDSession.handler (active weak) n sig dec (1,q) s).map
        (fun r => (outer q r.1 (packet vk saved r.2),u))) := by
  let P := proverP T
  let z := outer q [] (packet vk saved s)
  let j := SigChallengeIDVerifierOpenPort.spent s::SigChallengeIDVerifierJournal.journal s.verifiers
  have lens := ht
  change (SigChallengeIDProverOpenPort.packet vk saved j s).length≤T at lens
  simp [SigChallengeIDProverOpenPort.packet,SigChallengeIDControlPorts.pack,SigChallengeIDSlotOpening.bits] at lens
  have eq := SigChallengeIDProverOpenPort.law T q vk saved j s (by omega) (by omega) (by omega) (by omega)
  let r := SigChallengeIDProverOpenPort.reply s
  have st : SigChallengeIDProverOpenPort.packet vk saved j r.2=packet vk saved r.2 := by
    cases hh : s.impersonating <;> simp [r,SigChallengeIDProverOpenPort.reply,hh,j,packet,SigChallengeIDJournalFrame.word,
      SigChallengeIDProverOpenPort.packet,SigChallengeIDVerifierOpenPort.spent]
  have run : P.run z=outer q r.1 (packet vk saved r.2) := (lift_run _ _ _ _ _ _ eq).trans (by rw [st])
  have fit : Fits z (fun _ => T) := by intro i;fin_cases i <;> simp_all [z,outer,Inline.layout]
  have hh := SRuns.lift (ops':=ops) (srunsProg (.prog P) (wf_of_lf _ (prover_shape T).1) (fun _ => T))
  have cert := hh.mono (show (XProg.prog P).timeBoundT (fun _ => T)≤RejectionForward.work P.pcount T from
    timeBoundT_le_pcount P (prover_shape T).1 _ (fun _ => le_refl T)) (P':=fun x => x=z) (fun _ e => e ▸ fit)
  have actual := fwdRuns_of_sruns O _ _ cert z rfl
  rw [SigChallengeIDProverOpenPort.simulation _ (by cases weak <;> rfl) n sig dec q s]
  simp only [PMF.pure_map]
  simpa only [prover,XProg.denote,ProbOracleComp.runWith_sample,denote_eq_run_of_coinFree _ (prover_shape T).2,
    run,ProbComp.eval_pure,PMF.pure_map,P,z,r] using actual

theorem verifier_run {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W)
    (weak : Bool) (n T : ℕ) (q vk saved : W) (s : ID.GameState) (sig : W → PMF W) (dec : W → W → PMF W)
    (ok : valid n s) (hq : q.length≤T) (ht : (packet vk saved s).length≤T) :
    Relay.FwdRuns O (SigChallengeIDVerifierOpenPort.routine ops weak n (bound n T) T) (outer q [] (packet vk saved s))
      (fun u => (SigChallengeIDSession.handler (active weak) n sig dec (4,q) s).map
        (fun r => (outer q r.1 (packet vk saved r.2),u))) := by
  obtain ⟨v,a,p,x,j⟩ := inputs n T vk saved s ht
  exact SigChallengeIDVerifierOpenPort.forwards O weak n _ T q vk saved s sig dec ok hq ht v a p x j

end Foundations.SigChallengeIDSharedOpenPorts
