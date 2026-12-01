import Definitions.Def_Foundations_GaloisJournalFields
import Definitions.Def_Foundations_GaloisJournalSelect
import Definitions.Def_Foundations_GaloisOnlineCanonical

/-! Namespace the nonce and complete ciphertext records, retaining the transmitted tag and associated data. -/
set_option maxHeartbeats 2000000
namespace Foundations.GaloisJournalJob
open SigabaNeo Cslib Turing Tape Tape.Prog CSM TDFExchange
open GaloisRuntimeStream (W)
open GaloisRoundPacket (field ad msg)
open GaloisVerifyPacket (claim)
def nonce (iv : W) := encodeTuple [iv]
def entry (iv ad ct tag : W) := encodeTuple [iv,ad,ct,tag]
def needle (verify : Bool) (q : W) := if verify then entry (field q) (ad q) (msg q) (claim q) else nonce (field q)
def delta (verify : Bool) (q ans : W) := if verify then [] else [nonce (field q),entry (field q) (ad q) (ad ans) (field ans)]
def raw (B : ℕ) (verify : Bool) : Move (cap (8*(B+1))) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 10 0 (by decide) (by decide) (by decide)).seq <|
  (if verify then ((Move.write 11 3 (by decide)).seq <|
  (Move.write 11 4 (by decide)).seq <|
  (Move.write 11 5 (by decide)).seq <|
  (Move.write 11 6 (by decide)).seq <|
  (Move.write 15 11 (by decide))) else ((Move.copy 13 3).seq <|
  (Move.write 12 13 (by decide)).seq <|
  (Move.copy 13 12).seq <|
  (Move.write 11 3 (by decide)).seq <|
  (Move.write 11 4 (by decide)).seq <|
  (Move.write 11 8 (by decide)).seq <|
  (Move.write 11 7 (by decide)).seq <|
  (Move.write 14 13 (by decide)).seq <|
  (Move.write 14 11 (by decide)).seq <|
  (Move.write 15 12 (by decide)))).seq <|
  (Move.write 15 9 (by decide)).seq <|
  (Move.write 15 14 (by decide)).seq <|
  (Move.write 1 15 (by decide)).seq <|
  (Move.write 1 10 (by decide))
theorem layout (B : ℕ) (verify : Bool) (q ans log : W) (hq : q.length≤B) (ha : ans.length≤B) (hl : log.length≤B) :
    (router (raw B verify).block).run (encodeTuple (GaloisJournalFields.values q ans log))=
      PMF.pure (encodeTuple [NoncePadJournalGate.input (needle verify q) ans (encodeTuple (delta verify q ans)),log]) := by
  obtain ⟨i,a,m,c⟩ := GaloisJournalFields.sizes q
  obtain ⟨ta,ct,_,_⟩ := GaloisJournalFields.sizes ans
  cases verify <;> rw [run_move]
  all_goals first
    | solve | simp [raw,Move.seq,Move.read,Move.write,Move.copy,inputStore,GaloisJournalFields.values,nonce,entry,
        needle,delta,NoncePadJournalGate.input,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
    | solve | simp [GaloisJournalFields.values,GGM.length_encodeTuple',cap];omega
    | simp [raw,Move.seq,Move.read,Move.write,Move.copy,inputStore,GaloisJournalFields.values,encodeTuple_cons,
        encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega
noncomputable def machine (B H : ℕ) (verify : Bool) :=
  (GaloisJournalFields.machine B).andThenLin ((router (raw B verify).block).andThenLin (GaloisJournalSelect.machine (64*(B+1)) H))
theorem commit (B H : ℕ) (verify : Bool) (q ans : W) (xs : List W) (hq : q.length≤B) (ha : ans.length≤B)
    (hl : (encodeTuple xs).length≤B) (count : xs.length≤H) (each : ∀ w∈xs,w.length≤B) :
    (machine B H verify).run (encodeTuple [ans,q,encodeTuple xs])=PMF.pure
      (if needle verify q∈xs then encodeTuple [[],encodeTuple xs] else encodeTuple [ans,encodeTuple (delta verify q ans++xs)]) := by
  obtain ⟨i,a,m,c⟩ := GaloisJournalFields.sizes q
  obtain ⟨ta,ct,_,_⟩ := GaloisJournalFields.sizes ans
  have sz : (needle verify q).length≤64*(B+1) ∧ (encodeTuple (delta verify q ans)).length≤64*(B+1) := by
    cases verify <;> simp [needle,delta,entry,nonce,GGM.length_encodeTuple'] <;> omega
  rw [machine,Machine.run_andThenLin,GaloisJournalFields.fields B q ans _ hq ha hl,PMF.pure_bind,Machine.run_andThenLin,
    layout B verify q ans _ hq ha hl,PMF.pure_bind,GaloisJournalSelect.check _ H _ _ _ xs sz.1 (by omega) sz.2 (by omega) count
      (fun w hw => (each w hw).trans (by omega))]
  by_cases h : needle verify q∈xs <;> simp [h,delta,encodeTuple_cons,encodeTuple_nil] <;> cases verify <;> simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
end Foundations.GaloisJournalJob
