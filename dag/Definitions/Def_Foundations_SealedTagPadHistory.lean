import Definitions.Def_Foundations_SealedTagPadSigner
import Definitions.Def_Foundations_SealedTagTrialUpdate

/-! After the adaptive counter lookup, record exactly the wire ciphertext returned to the caller. -/
namespace Foundations.SealedTagPadHistory
open SigabaNeo Cslib Turing Tape Tape.Prog CSM TDFExchange
open SealedTagOneSignature (History W wire record)
open SealedTagAppendTape (tally state publicLog)
open SealedTagHistorySearch (packed)
def args (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 6 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 6 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 6 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 10 [false]).seq <|
  (Move.write 11 3 (by decide)).seq <|
  (Move.write 11 4 (by decide)).seq <|
  (Move.write 11 5 (by decide)).seq <|
  (Move.write 1 11 (by decide)).seq <|
  (Move.write 1 10 (by decide)).seq <|
  (Move.write 1 7 (by decide)).seq <|
  (Move.write 1 8 (by decide)).seq <|
  (Move.write 1 9 (by decide))
theorem prepare (B : ℕ) (pad m iv : W) (rs : History) (hp : pad.length≤B) (hm : m.length≤B) (hi : iv.length≤B)
    (hs : (state rs).length≤B) :
    (router (args B).block).run (encodeTuple [pad,m,iv,state rs])=
      PMF.pure (encodeTuple [encodeTuple [pad,m,iv],[false],tally rs,packed rs,publicLog rs]) := by
  have lim : (tally rs).length≤B ∧ (packed rs).length≤B ∧ (publicLog rs).length≤B := by
    simp [state,GGM.length_encodeTuple'] at hs;omega
  rw [run_move]
  · simp [args,Move.seq,Move.write,Move.read,Move.literal,inputStore,state,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [GGM.length_encodeTuple',cap];omega
  · simp [args,Move.seq,Move.write,Move.read,Move.literal,inputStore,state,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega
noncomputable def machine (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k : W) :=
  LinearSigma.Generic.stage B (args B) (SealedTagPadSigner.machine B p I k) (SealedTagTrialUpdate.commit B)
theorem commit (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k pad m iv : W) (rs : History)
    (hpw : (MAC.paramsWord p).length≤B) (hk : k.length≤B) (hp : pad.length≤B) (hi : iv.length≤B)
    (hm : m.length≤B) (hs : (state rs).length≤B)
    (fits : ∀ tag∈(MAC.sign p I k m).support,m.length+tag.length≤B ∧ (wire (record false m tag iv pad)).length≤B) :
    (machine B p I k).run (encodeTuple [pad,m,iv,state rs])=
      (MAC.sign p I k m).map (fun tag => let r := record false m tag iv pad;encodeTuple [wire r,state (r::rs)]) := by
  have lim : (tally rs).length≤B ∧ (packed rs).length≤B ∧ (publicLog rs).length≤B := by
    simp [state,GGM.length_encodeTuple'] at hs;omega
  let sr := SealedTagPadSigner.machine B p I k
  let cipher := fun tag => wire (record false m tag iv pad)
  let law := (MAC.sign p I k m).map (fun tag => encodeTuple [cipher tag,cipher tag])
  have run : sr.run (encodeTuple [pad,m,iv])=law := SealedTagPadSigner.signed B p I k pad m iv hpw hk hp hi hm (fun tag ht => (fits tag ht).1)
  let next := fun w => (SealedTagTrialUpdate.commit B).run (encodeTuple [w,[false],tally rs,packed rs,publicLog rs])
  have h := LinearSigma.Generic.stage_run B (args B) sr (SealedTagTrialUpdate.commit B) _ _
    [[false],tally rs,packed rs,publicLog rs] law next (prepare B pad m iv rs hp hm hi hs) run
    (by simp [GGM.length_encodeTuple',cap];omega) (fun _ _ => rfl)
  apply h.trans
  dsimp only [law]
  rw [PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro tag ht
  let r := record false m tag iv pad
  have hw := (fits tag ht).2
  change (SealedTagTrialUpdate.commit B).run (encodeTuple [encodeTuple [wire r,wire r],[false],tally rs,packed rs,publicLog rs])=_
  rw [SealedTagTrialUpdate.commit,Machine.run_andThenLin,SealedTagTrialUpdate.normalized B _ _ _ _ _ false hw hw lim.1 lim.2.1 lim.2.2,PMF.pure_bind]
  exact SealedTagAppendTape.law B r rs hw hw (by simpa [tally] using lim.1) lim.2.1 lim.2.2
end Foundations.SealedTagPadHistory
