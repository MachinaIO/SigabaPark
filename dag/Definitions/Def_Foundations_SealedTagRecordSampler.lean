import Definitions.Def_Foundations_SealedTagRecordTape
import Definitions.Def_Foundations_LinearSigma_Plumbing

/-! Sample both trial rows on tapes and preserve the entire chosen pad.
The unselected branch uses the supplied dummy signature, and the selected
branch accepts the actual MAC host reply as its tag. -/
namespace Foundations.SealedTagRecordSampler
open SigabaNeo Cslib Tape Tape.Prog CSM TDFExchange GGMHM GlueP
open SealedTagOneSignature (W record wire)
open LinearSigma.Generic (stage stage_run charge cost_stage)
def before (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq <|
  (Move.write 1 3 (by decide)).seq <|
  (Move.write 1 4 (by decide))
theorem beforeLaw (B : ℕ) (m tag : W) (hm : m.length≤B) (htag : tag.length≤B) :
    (router (before B).block).run (encodeTuple [m,tag])=PMF.pure (encodeTuple [[],m,tag]) := by
  rw [run_move]
  · simp [before,Move.seq,Move.write,Move.read,Move.copy,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [GGM.length_encodeTuple',cap];omega
  · simp [before,Move.seq,Move.write,Move.read,Move.copy,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega
def after (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 3 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 3 (by decide) (by decide) (by decide)).seq <|
  (Move.write 1 4 (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq <|
  (Move.write 1 6 (by decide)).seq <|
  (Move.write 1 7 (by decide))
theorem afterLaw (B : ℕ) (iv pad m tag : W) (hiv : iv.length≤B) (hpad : pad.length≤B) (hm : m.length≤B) (htag : tag.length≤B) :
    (router (after B).block).run (encodeTuple [encodeTuple [iv,pad],m,tag])=PMF.pure (encodeTuple [m,tag,iv,pad]) := by
  rw [run_move]
  · simp [after,Move.seq,Move.write,Move.read,Move.copy,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [GGM.length_encodeTuple',cap];omega
  · simp [after,Move.seq,Move.write,Move.read,Move.copy,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

noncomputable def machine (B v n : ℕ) (keep : Bool) :=
  stage B (before B) (SealedTagFreshMachine.core v n) ((router (after B).block).andThenLin (SealedTagRecordTape.machine B keep))

theorem law (B v n : ℕ) (keep : Bool) (m tag : W) (hv : v≤B) (hn : n≤B) (hm : m.length+tag.length≤B) :
    (machine B v n keep).run (encodeTuple [m,tag])=
    (uniformWord v).bind fun iv => (uniformWord n).map fun pad =>
      let r := record keep m tag iv pad
      encodeTuple [wire r,SealedTagRecordTape.privateWord r] := by
  let emit := fun z => ((router (after B).block).andThenLin (SealedTagRecordTape.machine B keep)).run (encodeTuple [z,m,tag])
  have eq := stage_run B (before B) (SealedTagFreshMachine.core v n) ((router (after B).block).andThenLin (SealedTagRecordTape.machine B keep))
    (encodeTuple [m,tag]) [] [m,tag] (SealedTagFreshMachine.distribution v n) emit (beforeLaw B _ _ (by omega) (by omega))
    (SealedTagFreshMachine.core_run ..) (by simp [cap,GGM.length_encodeTuple'];omega) (fun _ _ => rfl)
  rw [machine,eq,SealedTagFreshMachine.distribution,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro iv hi
  have hi := BitString.length_of_mem_support_uniformList hi
  rw [PMF.bind_map,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro pad hp
  have hp := BitString.length_of_mem_support_uniformList hp
  simp only [Function.comp_def,emit,Machine.run_andThenLin,afterLaw B iv pad m tag (by omega) (by omega) (by omega) (by omega),PMF.pure_bind]
  exact SealedTagRecordTape.law B keep m tag iv pad hm (by omega) (by omega)

def coinBound (v n : ℕ) := (KM+6*3^42*65*241)*(32*(v+n+1))^2
noncomputable def budget (B v n : ℕ) :=
  charge B (coinBound v n)*(500000*(TDFExchange.routeK*(B+1)^4)*(KM*(1024*(B+1))^2))
theorem cost (B v n : ℕ) (keep : Bool) : (machine B v n keep).cost≤budget B v n := by
  have hc := cost_boundedM_le _ (SealedTagFreshMachine.shape v n) 0
  have hp : 0+pcount (SealedTagFreshMachine.program v n)+2≤32*(v+n+1) := by
    simp [SealedTagFreshMachine.program,pcount,DHM.pcount_coinsP,pcount_frmL];omega
  have coin := hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))
  apply (cost_stage B _ _ _ _ (by exact of_decide_eq_true rfl) coin).trans
  apply Nat.mul_le_mul_left
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (TDFExchange.cost_router (after B).block (by exact of_decide_eq_true rfl))) (SealedTagRecordTape.cost ..)

end Foundations.SealedTagRecordSampler
