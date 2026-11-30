import Definitions.Def_Foundations_MACChallengeIDLocalJournalTape
import Definitions.Def_Foundations_SigChallengeIDCappedSessions

/-! # Storage and compiled cost of the local MAC signing journal -/
namespace Foundations.MACChallengeIDLocalJournalCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM ElGamalM MRoutine
open SigChallengeIDControlPorts (W)
open MACChallengeIDLocalJournalTape
open VerificationDenyTape (history pair)
open MultiTapeTM (frame)

theorem history_size (xs : Log) (n Z : ℕ) (h : ∀ x∈xs,x.1.length≤n ∧ x.2.length≤Z) :
    (history xs).length≤xs.length*(4*(n+Z)+5) := by
  induction xs with
  | nil => simp [history,encodeTuple_nil]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    change (frame (pair x) ++ history xs).length≤_
    simp only [List.length_append,MultiTapeTM.length_frame,pair,PRFMAC.length_two,List.length_cons]
    rw [Nat.succ_mul xs.length]
    omega

theorem storage (xs : Log) (n Z T : ℕ) (vk saved : W) (s : ID.GameState)
    (hs : SigChallengeIDCappedSessions.Inv n T s) (ht : xs.length≤T)
    (h : ∀ x∈xs,x.1.length≤n ∧ x.2.length≤Z) :
    (packet (SigChallengeIDVerifierOpenPort.packet vk saved s) xs).length ≤
      2*(2*(vk.length+saved.length)+2*T*(2*n+5)+8)+1 + T*(4*(n+Z)+5) := by
  have hb := SigChallengeIDCappedSessions.packet_size n T s vk saved hs
  have hh := history_size xs.reverse n Z (fun x hx => h x (by simpa using hx))
  simp only [List.length_reverse] at hh
  have hh' := hh.trans (Nat.mul_le_mul_right _ ht)
  simp only [packet,List.length_append,MultiTapeTM.length_frame]
  omega

def count (B R T : ℕ) := 24*(B+2)+T*(8*R+8)+15

theorem shape (ins : Bool) (B R T : ℕ) : (program ins B R T).LoopFree ∧ (program ins B R T).CoinFree := by
  have d := cf_rdN (8:Fin 12) 2 9 (B+1)
  have f := cf_frmN (2:Fin 12) 8 B
  have a := coinFree_appendP (2:Fin 12) 9 B
  have f' := cf_frmN (2:Fin 6) 4 B
  have a' := coinFree_appendP (2:Fin 6) 3 B
  have pre : (prepend B).CoinFree := by simp only [CoinFree] at *;simp [prepend,coinFreeB, *]
  have comp : ∀ P : Prog 6,P.CoinFree → (P.map SigChallengeIDJournalAllocate.emb).CoinFree :=
    fun P hp => (SigChallengeIDJournalAllocate.cf_map P).trans hp
  have cf₁ := comp _ pre
  have cf₂ := comp _ (RejectionTape.coinFree R T)
  cases ins <;> constructor
  all_goals first
    | solve | simp [program,unpack,pack,LoopFree,SigChallengeIDJournalAllocate.lf_map,prepend,
        RejectionTape.loopFree,lf_rdN,lf_frmN,loopFree_appendP]
    | simp only [CoinFree] at *;simp [program,unpack,pack,coinFreeB, *]

theorem size (ins : Bool) (B R T : ℕ) : (program ins B R T).pcount≤count B R T := by
  cases ins <;> simp [program,unpack,pack,count,pcount,SigChallengeIDJournalAllocate.size_map,
    prepend,pcount_rdN,pcount_frmN,pcount_appendP,RejectionTape.count] <;> omega

noncomputable def routine (ops : ℕ) (ins : Bool) (B R T : ℕ) : Relay.FwdRoutine 12 ops :=
  let P := program ins B R T
  fwdF (liftOps (ops':=ops) (XProg.prog P).compile) (RejectionForward.work P.pcount B)

theorem resources (ops : ℕ) (ins : Bool) (B R T : ℕ) :
    (routine ops ins B R T).time≤RejectionForward.work (count B R T) B ∧
    Fintype.card (routine ops ins B R T).State≤60*count B R T := by
  have sz := size ins B R T
  refine ⟨Nat.mul_le_mul sz (by omega),?_⟩
  rw [routine,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  exact (DHM.size_le_of_loopFree (shape ins B R T).1).trans (Nat.mul_le_mul_left _ sz)

end Foundations.MACChallengeIDLocalJournalCost
