import Definitions.Def_Foundations_SigChallengeIDFinishPacket
import Definitions.Def_Foundations_SigChallengeIDResponseCost

/-! # Compiled verification-call and first-witness continuation -/
namespace Foundations.SigChallengeIDFinishCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open SigChallengeIDFinishPacket (load wire endP)
open SigChallengeIDPacketRetirement (dispatch lo)
def limit (n B : ℕ) := 4*B+4*n+12
def pre (n B : ℕ) := dispatch true n B ⨾ load (limit n B)
def post (n B : ℕ) := endP (limit n B)
def budget (n B : ℕ) := 4*limit n B+20
noncomputable def port {ops : ℕ} (op : Fin ops) (n B : ℕ) :=
  SigChallengeIDOptionalQuery.routine op (pre n B) (post n B) (limit n B) 2 (budget n B)

private theorem mapped {a b : ℕ} (f : Fin a → Fin b) (P : Prog a) :
    ((P.map f).LoopFree ↔ P.LoopFree) ∧ (P.map f).coinFreeB=P.coinFreeB ∧ (P.map f).pcount=P.pcount := by
  induction P <;> simp_all [Prog.map,LoopFree,coinFreeB,pcount]

theorem pre_bounds (n B : ℕ) : (pre n B).LoopFree ∧ (pre n B).CoinFree ∧
    (pre n B).pcount≤SigChallengeIDDispatchCost.count n B+12*limit n B+30 := by
  have h := SigChallengeIDDispatchCost.shape true n B
  have f := cf_frmN (4:Fin 24) 5 (limit n B)
  have g := cf_frmN (21:Fin 24) 4 (limit n B)
  refine ⟨?_,?_,?_⟩
  · simp [pre,load,wire,LoopFree,Prog.nop,h.1,lf_frmN]
  · simp only [CoinFree] at *;simp [pre,load,wire,coinFreeB,Prog.nop,h.2.1, *]
  · simp [pre,load,wire,pcount,Prog.nop,pcount_frmN];have := h.2.2;omega

theorem post_bounds (n B : ℕ) : (post n B).LoopFree ∧ (post n B).CoinFree ∧
    (post n B).pcount≤80*(limit n B+2) := by
  let M := limit n B
  have u := SigChallengeIDJournalFrame.unpack_shape (limit n B)
  have p := SigChallengeIDJournalFrame.put_shape (limit n B)
  have c := SigChallengeIDJournalFrame.count (limit n B)
  have f := cf_frmN (8:Fin 24) 16 (limit n B)
  have lf (P : Prog 12) := (mapped lo P).1
  have cf (P : Prog 12) := (mapped lo P).2.1
  have sz (P : Prog 12) := (mapped lo P).2.2
  open SigChallengeIDFirstWitnessTape SigChallengeIDDecisionPacket in
    refine ⟨?_,?_,?_⟩
    · simp [post,endP,SigChallengeIDDecisionPacket.program,prepare,SigChallengeIDFirstWitnessTape.program,chooseP,saveP,
        Prog.nop,LoopFree,lf,lf_frmN,u.1,p.1]
    · simp only [CoinFree] at *;simp [post,endP,SigChallengeIDDecisionPacket.program,prepare,SigChallengeIDFirstWitnessTape.program,
        chooseP,saveP,Prog.nop,coinFreeB,cf,p.2,u.2, *]
    · simp [post,endP,SigChallengeIDDecisionPacket.program,prepare,SigChallengeIDFirstWitnessTape.program,chooseP,saveP,
        Prog.nop,pcount,sz,pcount_frmN];omega

theorem resources {ops : ℕ} (op : Fin ops) (n B : ℕ) :
    let M := limit n B
    let V := budget n B
    let C := SigChallengeIDDispatchCost.count n B+12*M+30
    let D := 80*(M+2)
    (port op n B).time ≤ RejectionForward.work C V+
        (max (queryTime M 2) (RejectionForward.work 1 V)+1)+RejectionForward.work D V ∧
    Fintype.card (port op n B).State ≤ 60*(C+D+1)+13 := by
  intro M V C D
  have h := pre_bounds n B
  have g := post_bounds n B
  have hc : (pre n B).pcount≤C := h.2.2
  have hd : (post n B).pcount≤D := g.2.2
  have h₁ := DHM.size_le_of_loopFree h.1
  have h₂ := DHM.size_le_of_loopFree g.1
  have h₃ := DHM.size_le_of_loopFree (show (Prog.nop (20:Fin 24)).LoopFree from trivial)
  have hn : (Prog.nop (20:Fin 24)).pcount=1 := rfl
  constructor
  · exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul hc (by omega)) _) (Nat.mul_le_mul hd (by omega))
  · rw [port,SigChallengeIDResponseCost.states];rw [hn] at h₃;omega

end Foundations.SigChallengeIDFinishCost
