import Definitions.Def_Foundations_BLSQuotaPorts
import Definitions.Def_Foundations_BLSSharedHost

/-! # BLS native two-port handler on a serialized private state -/
namespace Foundations.BLSQuotaMachine
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSRecognition BLSQuotaPorts
open ShamirRoot Cascade.PacketChain Cascade.PacketRoute GGM GGMHM GlueP Cascade.RedLookup SigabaNeo.Tape.Prog

theorem append_tuple (xs ys : List Word) : encodeTuple xs ++ encodeTuple ys=encodeTuple (xs++ys) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append,encodeTuple_cons,List.append_assoc,ih]

noncomputable def finish (B : ℕ) (hash : Bool) := chain (openReply B) (fun C => saveReply C hash)

theorem finish_run (B : ℕ) (hash : Bool) (pk u v tok ans tab : Word)
    (hl : (encodeTuple [encodeTuple [ans,tab],pk,u,v,tok]).length≤B) :
    (finish B hash).M.run (encodeTuple [encodeTuple [ans,tab],pk,u,v,tok]) =
      PMF.pure (encodeTuple [allowed hash tok ans,state pk u v (remaining hash tok) tab]) := by
  apply pure_chain _ _ _ _ ((openReply_run _ _ _ _ _ _ hl).trans (congrArg PMF.pure (append_tuple ..)))
  exact saveReply_run _ hash ans tab pk u v tok

noncomputable def authorized (P : Certified.Params) (hash : Bool) (Q t L N B : ℕ) :=
  carry (prepare B) (fun C => BLSTableReply.stage P hash Q t L N C) (fun C => finish C hash)

def table {I : Type} (P : Certified.Params) (code : I ↪ Word) (s : List (I × Entry P)) :=
  tableWord (BLSCacheMachine.repr code (BLSPrivateLookup.wire P) s)

theorem accepted {I : Type} [DecidableEq I] (P : Certified.Params) (code : I ↪ Word) (hash : Bool)
    (Q t L N B : ℕ) (i : I) (s : List (I × Entry P)) (a b : Scalar P) (pk tok : Word)
    (hi : (code i).length≤L) (hn : s.length≤N) (hist : ∀ x∈s,(code x.1).length≤L)
    (h : (admitted (code i) pk (P.val.g1 a.val) (P.val.g1 b.val) tok (table P code s)).length≤B) :
    (authorized P hash Q t L N B).M.run (admitted (code i) pk (P.val.g1 a.val) (P.val.g1 b.val) tok (table P code s)) =
      (memoize (fun _ : I => BLSBoundedReduction.entries P Q t) i s).map
        (fun (e,st) => encodeTuple [allowed hash tok (BLSTableReply.reply P hash a b e),
          state pk (P.val.g1 a.val) (P.val.g1 b.val) (remaining hash tok) (table P code st)]) := by
  let u := P.val.g1 a.val
  let v := P.val.g1 b.val
  let F := memoize (fun _ : I => BLSBoundedReduction.entries P Q t) i s
  rw [←PMF.bind_pure_comp]
  apply carry_run _ _ _ _ _ _ (prepare_run B _ _ _ _ _ _ h) F
    (fun (e,st) => encodeTuple [BLSTableReply.reply P hash a b e,table P code st])
  · intro hl
    apply BLSTableReply.run P code hash Q t L N _ i s a b hi hn hist
    exact (field_len _ _ List.mem_cons_self).trans hl
  · rintro ⟨e,st⟩ _ hl
    exact finish_run _ hash pk u v tok _ _ hl

noncomputable def handler {I : Type} (P : Certified.Params) {code : I ↪ Word} (R : Message code) (hash : Bool)
    (Q t L N B : ℕ) :=
  chain (openState B) fun C =>
    chain (gate C) fun D => BLSAdmission.stage R D (authorized P hash Q t L N D)

open Classical in
theorem route {I : Type} (P : Certified.Params) {code : I ↪ Word} (R : Message code) (hash : Bool)
    (Q t L N B : ℕ) (q pk u v tok tab : Word) (h : (encodeTuple [q,state pk u v tok tab]).length≤B) :
    let C := (openState B).bound
    let D := (gate C).bound
    (handler P R hash Q t L N B).M.run (encodeTuple [q,state pk u v tok tab]) =
      if ∃ i,code i=q then (authorized P hash Q t L N D).M.run (admitted q pk u v tok tab)
      else PMF.pure (reject (state pk u v tok tab)) := by
  apply pure_chain _ _ _ _ ((openState_run _ _ _ h).trans (congrArg PMF.pure (append_tuple [q] [pk,u,v,tok,tab])))
  intro hl
  apply pure_chain _ _ _ _ (gate_run _ _ _ _ _ _ _ hl)
  intro hb
  exact BLSAdmission.law _ _ _ _ _ _ hb

end Foundations.BLSQuotaMachine
