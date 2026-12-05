import Definitions.Def_Foundations_SealedTagAppendTape
import Definitions.Def_Foundations_LinearSigma_Plumbing

/-! Run the candidate extractor on the two live histories and retain the state on its private tape. -/
namespace Foundations.SealedTagTrialFinish
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM CSM TDFExchange
open SealedTagOneSignature (History W candidate wire)
open SealedTagAppendTape (state tally publicLog)
open SealedTagHistorySearch (packed)
open SealedTagRecordTape (privateWord)
def packet (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 5 3).seq <|
  (Move.read 6 5 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 5 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 5 (by decide) (by decide) (by decide)).seq <|
  (Move.write 9 4 (by decide)).seq <|
  (Move.write 9 7 (by decide)).seq <|
  (Move.write 9 8 (by decide)).seq <|
  (Move.write 1 9 (by decide)).seq <|
  (Move.write 1 3 (by decide))
theorem routed (B : ℕ) (q : W) (rs : History) (hq : q.length≤B) (hs : (state rs).length≤B) :
    (router (packet B).block).run (encodeTuple [state rs,q])=
      PMF.pure (encodeTuple [encodeTuple [q,packed rs,publicLog rs],state rs]) := by
  have bounds : (tally rs).length≤B ∧ (packed rs).length≤B ∧ (publicLog rs).length≤B := by
    simp only [state,GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil,List.length_cons] at hs
    omega
  rw [run_move]
  · simp [packet,Move.read,Move.write,Move.copy,Move.seq,inputStore,state,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [GGM.length_encodeTuple',cap];omega
  · simp [packet,Move.read,Move.write,Move.copy,Move.seq,inputStore,state,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega
noncomputable def machine (B j n t : ℕ) := (router (packet B).block).andThenLin (Carry.onFirst (SealedTagReplayTerminal.machine B j n t) (cap B))
theorem extract (B j n t : ℕ) (q : W) (rs : History) (hq : q.length≤B) (hs : (state rs).length≤B)
    (sz : rs.length≤j) (fit : ∀ r∈rs,(privateWord r).length≤B) (pub : ∀ r∈rs,(wire r).length≤B)
    (pads : ∀ r∈rs,∀ v∈r.kept,v.2.length≤n) :
    (machine B j n t).run (encodeTuple [state rs,q])=PMF.pure (encodeTuple [candidate n t q rs,state rs]) := by
  have h := hs
  simp only [state,GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil,List.length_cons] at h
  rw [machine,Machine.run_andThenLin,routed B q rs hq hs,PMF.pure_bind,encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by
      simp [cap,length_frame,GGM.length_encodeTuple'];omega),publicLog,SealedTagReplayTerminal.compiled B j n t q rs hq sz fit pub pads,PMF.pure_map]
  rfl
end Foundations.SealedTagTrialFinish
