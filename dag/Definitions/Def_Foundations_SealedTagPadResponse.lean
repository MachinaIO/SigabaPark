import Definitions.Def_Foundations_SealedTagPadHistory
import Definitions.Def_Foundations_SealedTagPadRequest

/-! Carry the raw policy decision through local signing. On denial restore the prior journal. -/
namespace Foundations.SealedTagPadResponse
open SigabaNeo Cslib Turing Tape Tape.Prog CSM TDFExchange
open SealedTagOneSignature (History W record wire)
open SealedTagAppendTape (state)
def args (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 5 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 5 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 5 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 5 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 11 9).seq <|
  (Move.write 10 3 (by decide)).seq <|
  (Move.write 10 6 (by decide)).seq <|
  (Move.write 10 4 (by decide)).seq <|
  (Move.write 10 9 (by decide)).seq <|
  (Move.write 1 10 (by decide)).seq <|
  (Move.write 1 8 (by decide)).seq <|
  (Move.write 1 11 (by decide))
theorem parsed (B : ℕ) (p : MAC.Params) (pad iv m : W) (rs : History) (hp : pad.length≤B) (hi : iv.length≤B)
    (hm : m.length≤B) (hs : (state rs).length≤B) :
    (router (args B).block).run (encodeTuple [pad,iv,SealedTagTrialRequest.saved p 0 m rs])=
      PMF.pure (encodeTuple [encodeTuple [pad,m,iv,state rs],EtMM.flagW (decide (MAC.IsMsg p m)),state rs]) := by
  have hf : (EtMM.flagW (decide (MAC.IsMsg p m))).length≤1 := by cases decide (MAC.IsMsg p m) <;> decide
  unfold SealedTagTrialRequest.saved
  generalize e : [decide (rs.length=0)] = count
  have hcount : count.length=1 := by rw [←e];rfl
  generalize had : EtMM.flagW (decide (MAC.IsMsg p m))=flag at hf ⊢
  rw [run_move]
  · simp [args,SealedTagTrialRequest.saved,Move.seq,Move.write,Move.read,Move.copy,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [SealedTagTrialRequest.saved,GGM.length_encodeTuple',cap];omega
  · simp [args,SealedTagTrialRequest.saved,Move.seq,Move.write,Move.read,Move.copy,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega
noncomputable def machine (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k : W) :=
  LinearSigma.Generic.stage B (args B) (SealedTagPadHistory.machine B p I k) (SealedTagTrialReply.last (256*(B+1)))
noncomputable def outcome (p : MAC.Params) (I : Impl MAC.sig) (k pad iv m : W) (rs : History) : PMF (W × History) :=
  if MAC.IsMsg p m then (MAC.sign p I k m).map (fun t => let r := record false m t iv pad;(wire r,r::rs))
  else PMF.pure ([],rs)
theorem response (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k pad iv m : W) (rs : History)
    (hpw : (MAC.paramsWord p).length≤B) (hk : k.length≤B) (hp : pad.length≤B) (hi : iv.length≤B)
    (hm : m.length≤B) (hs : (state rs).length≤B) (fits : ∀ tag∈(MAC.sign p I k m).support,
      m.length+tag.length≤B ∧ (wire (record false m tag iv pad)).length≤B) :
    (machine B p I k).run (encodeTuple [pad,iv,SealedTagTrialRequest.saved p 0 m rs])=
      (outcome p I k pad iv m rs).map (fun z => encodeTuple [z.1,state z.2]) := by
  let yes := decide (MAC.IsMsg p m)
  let output := fun tag => let r := record false m tag iv pad;encodeTuple [wire r,state (r::rs)]
  let last := fun r => (SealedTagTrialReply.last (256*(B+1))).run (encodeTuple [r,EtMM.flagW yes,state rs])
  have hf : (EtMM.flagW yes).length≤1 := by cases yes <;> decide
  have h := LinearSigma.Generic.stage_run B (args B) _ _ _ _ [EtMM.flagW yes,state rs]
    ((MAC.sign p I k m).map output) last (parsed B p pad iv m rs hp hi hm hs) (SealedTagPadHistory.commit B p I k pad m iv rs hpw hk hp hi hm hs fits)
    (by simp [GGM.length_encodeTuple',cap];omega) (fun _ _ => rfl)
  apply h.trans
  rw [PMF.bind_map]
  have lim (tag : W) (ht : tag∈(MAC.sign p I k m).support) : (output tag).length≤256*(B+1) := by
    have hw := (fits tag ht).2
    simp [state,GGM.length_encodeTuple',SealedTagAppendTape.tally,List.length_replicate] at hs
    simp [output,state,SealedTagAppendTape.tally,SealedTagAppendTape.publicLog,SealedTagHistorySearch.packed,
      SealedTagRecordTape.privateWord,wire,record,encodeTuple_cons,encodeTuple_nil,MultiTapeTM.length_frame] at hw ⊢
    simp [SealedTagAppendTape.publicLog,SealedTagHistorySearch.packed] at hs
    omega
  by_cases admit : MAC.IsMsg p m
  · simp only [outcome,admit,ite_true,PMF.map_comp]
    rw [←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro tag ht
    simpa [last,yes,admit,output] using SealedTagTrialReply.finished (256*(B+1)) (output tag) (state rs) yes (lim tag ht) (by omega)
  · simp only [outcome,admit,ite_false,PMF.pure_map]
    rw [←PMF.bind_const (MAC.sign p I k m) (PMF.pure (encodeTuple [[],state rs]))]
    apply Probability.PMF.bind_congr_on_support
    intro tag ht
    simpa [last,yes,admit] using SealedTagTrialReply.finished (256*(B+1)) (output tag) (state rs) yes (lim tag ht) (by omega)
end Foundations.SealedTagPadResponse
