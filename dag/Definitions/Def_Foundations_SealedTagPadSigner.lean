import Definitions.Def_Foundations_SealedTagRecordTape
import Definitions.Def_Foundations_OneAssociatedSealTape

/-! Local PRF-observer encryption after the external pad has arrived. The native MAC signs the unframed message. -/
namespace Foundations.SealedTagPadSigner
open SigabaNeo Tape Tape.Prog Cslib Turing CSM TDFExchange
open OneAssociatedGame (W)
open LinearSigma.Generic (stage stage_run charge cost_stage)
open RevocationTree.Call (single singleCost single_cost)
open SealedTagOneSignature (record wire)
def args (B : ℕ) (pw k : W) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 6 pw).seq <|
  (Move.literal 7 k).seq <|
  (Move.write 8 6 (by decide)).seq <|
  (Move.write 8 7 (by decide)).seq <|
  (Move.copy 9 4).seq <|
  (Move.write 8 9 (by decide)).seq <|
  (Move.write 1 8 (by decide)).seq <|
  (Move.write 1 4 (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq <|
  (Move.write 1 3 (by decide))
theorem argsLaw (B : ℕ) (pw k pad m iv : W) (h₀ : pw.length≤B) (h₁ : k.length≤B) (h₂ : pad.length≤B) (h₃ : m.length≤B) (h₄ : iv.length≤B) :
    (router (args B pw k).block).run (encodeTuple [pad,m,iv])=PMF.pure (encodeTuple [encodeTuple [pw,k,m],m,iv,pad]) := by
  rw [run_move]
  · simp [args,Move.copy,Move.seq,Move.write,Move.read,Move.literal,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [GGM.length_encodeTuple',cap];omega
  · simp [args,Move.copy,Move.seq,Move.write,Move.read,Move.literal,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega
def order (B : ℕ)  : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 1 4 (by decide)).seq <|
  (Move.write 1 3 (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq <|
  (Move.write 1 6 (by decide))
theorem orderLaw (B : ℕ) (t m iv pad : W) (h₀ : t.length≤B) (h₁ : m.length≤B) (h₂ : iv.length≤B) (h₃ : pad.length≤B) :
    (router (order B ).block).run (encodeTuple [t,m,iv,pad])=PMF.pure (encodeTuple [m,t,iv,pad]) := by
  rw [run_move]
  · simp [order,Move.seq,Move.write,Move.read,Move.literal,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [GGM.length_encodeTuple',cap];omega
  · simp [order,Move.seq,Move.write,Move.read,Move.literal,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

noncomputable def finish (B : ℕ) := (router (order B).block).andThenLin (SealedTagRecordTape.machine B false)
noncomputable def machine (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k : W) :=
  stage B (args B (MAC.paramsWord p) k) (single (I.machine MAC.Alg.sign)) (finish B)
theorem signed (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k pad m iv : W)
    (hpw : (MAC.paramsWord p).length≤B) (hk : k.length≤B) (hp : pad.length≤B) (hi : iv.length≤B) (hm : m.length≤B)
    (fits : ∀ t∈(MAC.sign p I k m).support,m.length+t.length≤B) :
    (machine B p I k).run (encodeTuple [pad,m,iv])=
      (MAC.sign p I k m).map (fun t => let w := wire (record false m t iv pad); encodeTuple [w,w]) := by
  let a := encodeTuple [MAC.paramsWord p,k,m]
  have run : (single (I.machine MAC.Alg.sign)).run a=MAC.sign p I k m := by
    rw [RevocationTree.Call.single_run,MAC.sign,Glue.out1_eq_map _ _ rfl]
  rw [←PMF.bind_pure_comp]
  apply stage_run _ _ _ _ _ a [m,iv,pad] _ _ (argsLaw B _ _ _ _ _ hpw hk hp hm hi) run
  · simp [a,GGM.length_encodeTuple',cap];omega
  · intro t ht
    have h := fits t ht
    rw [finish,Machine.run_andThenLin,orderLaw B t m iv pad (by omega) hm hi hp,PMF.pure_bind,
      SealedTagRecordTape.law B false m t iv pad h hi hp]
    rfl
noncomputable def budget (B : ℕ) (I : Impl MAC.sig) := charge B (singleCost (I.machine MAC.Alg.sign).cost)*
  (500000*(routeK*(B+1)^4)*(GGMHM.KM*(1024*(B+1))^2))
theorem cost (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k : W) :
    (machine B p I k).cost≤budget B I := by
  apply (cost_stage _ _ _ _ _ (by exact of_decide_eq_true rfl) (single_cost _)).trans
  apply Nat.mul_le_mul_left
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_router _ (by exact of_decide_eq_true rfl))) (SealedTagRecordTape.cost ..)
end Foundations.SealedTagPadSigner
