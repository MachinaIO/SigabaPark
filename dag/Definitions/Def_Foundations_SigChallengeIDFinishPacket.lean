import Definitions.Def_Foundations_SigChallengeIDDecisionPacket
import Definitions.Def_Foundations_SigChallengeIDOptionalQuery

/-! # Wiring the verifier row and submitted response to the verification channel
The verification request carries exactly the two primitive fields. Two returned
bits suffice to distinguish the sole accepting word from every other reply.
-/
namespace Foundations.SigChallengeIDFinishPacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open SigChallengeIDControlPorts (W)
open SigChallengeIDJournalFrame (outer word)
open SigChallengeIDPacketRetirement (halves spare zero)
open SigChallengeIDVerifierJournal (row)
open SigChallengeIDFirstWitnessTape (savedWord retain)
open MultiTapeTM (frame)

def wire (B : ℕ) : Prog 24 :=
  .prim (.copy 4 1) ⨾ .prim (.tail 4) ⨾ .prim (.tail 4) ⨾ .prim (.copy 5 17) ⨾ frmN 4 5 B ⨾
    frmN 21 4 B ⨾ .prim (.snoc 21 true) ⨾ .prim (.snoc 21 true) ⨾ .prim (.snoc 19 true)
def load (B : ℕ) : Prog 24 := .ifBlank 1 (Prog.nop 1) (wire B)
def ready (q st c z : W) (b : Bool) : Store 24 :=
  Function.update (Function.update (halves (outer q (row (some (c,b))) st) (spare z))
    21 (frame (encodeTuple [c,z])++unary 2)) 19 [true]
def endP (B : ℕ) : Prog 24 :=
  .prim (.copy 18 20) ⨾ .prim (.clear 20) ⨾ .prim (.clear 19) ⨾ .prim (.clear 21) ⨾ SigChallengeIDDecisionPacket.program B

theorem load_run (B : ℕ) (q st c z : W) (b : Bool) (hp : (encodeTuple [c,z]).length≤B) :
    (load B).run (halves (outer q (row (some (c,b))) st) (spare z))=ready q st c z b := by
  have hz : z.length≤B := by rw [PRFMAC.length_two] at hp;omega
  rw [load,run_ifBlank,if_neg (by change ¬(true::_)=[];simp)]
  simp only [wire,run_seq,run_prim,Prim.apply]
  rw [run_frmN (o:=4) (a:=5) (by decide) _ _ (by exact hz),
    run_frmN (o:=21) (a:=4) (by decide) _ _ (by simpa [halves,outer,Inline.layout,row,spare,encodeTuple_cons,encodeTuple_nil] using hp)]
  funext i;fin_cases i <;> simp [ready,halves,outer,Inline.layout,spare,row,zero,encodeTuple_cons,encodeTuple_nil,unary,List.append_assoc]

theorem load_invalid (B : ℕ) (q st z : W) :
    (load B).run (halves (outer q [] st) (spare z))=halves (outer q [] st) (spare z) := by
  rw [load,run_ifBlank,if_pos (show halves (outer q [] st) (spare z) 1=[] from rfl),run_nop]

theorem take_decision (reply : W) : (reply.take 2==encBit true)=(reply==encBit true) := by
  rcases reply with _|⟨b,_|⟨b',bs⟩⟩ <;> simp [encBit,Bool.beq_eq_decide_eq,beq_iff_eq]

theorem finish (B : ℕ) (q vk rows live c z reply : W) (old : Option (W × W)) (p t attempt : Bool)
    (hv : vk.length≤B) (hs : (savedWord old).length≤B) (hj : rows.length+1≤B) (hl : live.length≤B)
    (hp : (encodeTuple [c,z]).length≤B) :
    let ok := reply==encBit true
    (endP B).run (Function.update (ready q (word p t vk (savedWord old) rows live) c z attempt) 20 (reply.take 2))=
      halves (outer q (encBit ok) (word p t vk (savedWord (retain old attempt ok c z)) rows live)) zero := by
  have move (st : W) (a : W) : (Prim.clear 21).apply ((Prim.clear 19).apply ((Prim.clear 20).apply ((Prim.copy 18 20).apply
      (Function.update (ready q st c z attempt) 20 a))))=SigChallengeIDDecisionPacket.returned q (row (some (c,attempt))) st z a := by
    funext i;fin_cases i <;> rfl
  simp only [endP,run_seq,run_prim,move,SigChallengeIDDecisionPacket.valid_run B q vk rows live c z (reply.take 2) old p t attempt hv hs hj hl hp,take_decision]

theorem invalid (B : ℕ) (q st z : W) :
    (endP B).run (halves (outer q [] st) (spare z))=halves (outer q [] st) zero := by
  have eq : (Prim.clear 21).apply ((Prim.clear 19).apply ((Prim.clear 20).apply ((Prim.copy 18 20).apply
    (halves (outer q [] st) (spare z)))))=SigChallengeIDDecisionPacket.returned q [] st z [] := by
    funext i;fin_cases i <;> rfl
  simp only [endP,run_seq,run_prim,eq,SigChallengeIDDecisionPacket.invalid_run]

end Foundations.SigChallengeIDFinishPacket
