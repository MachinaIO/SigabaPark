import Definitions.Def_Foundations_MerkleDamgard_LoopCost

/-! # The PRF cascade round on framed blocks

The residual message stays tuple-encoded, so a zero-bit block still consumes one
frame. Each active round supplies the last PRF output as the next key. The round
and final programs are independent of all security parameters and lengths. -/

namespace Foundations.Cascade.Tape

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MerkleDamgard.MDL

/-- The pending call and the continuation after preparing the next block. -/
def next (pw t : List Bool) : List (List Bool) → List Bool
  | [] => stW [] pw [] [false] t
  | b :: bs => stW (encodeTuple [pw, t, b]) pw (encodeTuple bs) [true] t

def active : XProg 17 :=
  .seq (unfrX 4 16 (by decide)) <|
  .seq (appFr 10 3 (by decide)) <|
  .seq (appFr 10 6 (by decide)) <|
  .seq (appFr 10 16 (by decide)) <|
  .seq (appFr 9 10 (by decide)) <|
  .seq (appFr 9 3 (by decide)) <|
  .seq (appFr 9 4 (by decide)) <|
  .seq (.prog (apW 9 [true, true, false])) (appFr 9 6 (by decide))

def advance : XProg 17 := .ifBlank 4 emptyB active

theorem run_advance (x w g pw a t : List Bool) (xs : List (List Bool)) :
    Prog.run advance.flat (cs2 x w g pw (encodeTuple xs) a t [] [] [] [] []) 9 = next pw t xs := by
  cases xs with
  | nil =>
    simp only [advance, XProg.flat, Prog.run_ifBlank]
    rw [if_pos (by rfl), next]
    simp only [emptyB, XProg.flat, Prog.run_seq]
    rw [cs_apW9, cs_appFr 9 3 _ (by decide) (by decide), upd9, cs_apW9,
      cs_appFr 9 6 _ (by decide) (by decide), upd9]
    simp [cs2, stW, Prog.encodeTuple_cons, Prog.encodeTuple_nil, MultiTapeTM.frame]
  | cons b bs =>
    simp only [advance, XProg.flat, Prog.run_ifBlank]
    rw [if_neg (by simp [cs2, Prog.encodeTuple_cons, MultiTapeTM.frame]), next]
    simp only [active, XProg.flat, Prog.run_seq]
    rw [run_unfrX 4 16 _ _ b (encodeTuple bs) (Prog.encodeTuple_cons ..) rfl, upd4, upd16, upd7,
      cs_appFr 10 3 _ (by decide) (by decide), upd10,
      cs_appFr 10 6 _ (by decide) (by decide), upd10,
      cs_appFr 10 16 _ (by decide) (by decide), upd10,
      cs_appFr 9 10 _ (by decide) (by decide), upd9,
      cs_appFr 9 3 _ (by decide) (by decide), upd9,
      cs_appFr 9 4 _ (by decide) (by decide), upd9, cs_apW9,
      cs_appFr 9 6 _ (by decide) (by decide), upd9]
    simp [cs2, stW, Prog.encodeTuple_cons, Prog.encodeTuple_nil, MultiTapeTM.frame, List.append_assoc]

/-- First parse the retained state and recover either the active call's result
or the saved chaining value, then prepare the following block. -/
def roundP : XProg 17 := .seq parse4 (.seq restB advance)

theorem run_roundP_act (t' pw t : List Bool) (xs : List (List Bool)) :
    Prog.run roundP.flat (inputStore 0 (MultiTapeTM.frame (MultiTapeTM.frame t') ++
      stR pw (encodeTuple xs) [true] t)) 9 = next pw t' xs := by
  simp only [roundP, XProg.flat, Prog.run_seq, stR, Prog.encodeTuple_cons, Prog.encodeTuple_nil,
    List.append_nil]
  rw [run_parse4]
  simp only [restB, XProg.flat, Prog.run_seq, Prog.run_ifBit]
  rw [show MultiTapeTM.frame t = MultiTapeTM.frame t ++ [] by simp, cs_unfr05,
    if_pos (show hd (cs2 _ _ _ _ _ ([] ++ [true]) _ _ _ _ _ _ 5) = true from rfl),
    cs_unfr02, show MultiTapeTM.frame t' = MultiTapeTM.frame t' ++ [] by simp, cs_unfr16]
  simpa using run_advance _ _ _ _ _ _ xs

theorem run_roundP_idle (w pw t : List Bool) (xs : List (List Bool)) :
    Prog.run roundP.flat (inputStore 0 (MultiTapeTM.frame w ++ stR pw (encodeTuple xs) [false] t)) 9 =
      next pw t xs := by
  simp only [roundP, XProg.flat, Prog.run_seq, stR, Prog.encodeTuple_cons, Prog.encodeTuple_nil,
    List.append_nil]
  rw [run_parse4]
  simp only [restB, XProg.flat, Prog.run_seq, Prog.run_ifBit]
  rw [show MultiTapeTM.frame t = MultiTapeTM.frame t ++ [] by simp, cs_unfr05,
    if_neg (by simp [hd, cs2]), cs_unfr06]
  simpa using run_advance _ _ _ _ _ _ xs

theorem wf_roundP : roundP.WF :=
  ⟨⟨wf_unfrX .., wf_unfrX .., wf_unfrX ..⟩,
   ⟨wf_unfrX .., ⟨wf_unfrX .., wf_unfrX ..⟩, wf_unfrX ..⟩,
   ⟨wf_apW .., wf_appFr .., wf_apW .., wf_appFr ..⟩,
   wf_unfrX .., wf_appFr .., wf_appFr .., wf_appFr .., wf_appFr ..,
   wf_appFr .., wf_appFr .., wf_apW .., wf_appFr ..⟩

theorem cf_roundP : roundP.CoinFree := rfl

theorem p2_roundP : ∃ A B, P2 roundP A B := by
  obtain ⟨A, B, hA⟩ := p2_appFr
  have hU := p2_unfrX
  have hP := (hU 0 1 (by decide)).seq ((hU 0 3 (by decide)).seq (hU 0 4 (by decide)))
  have hR := (hU 0 5 (by decide)).seq (P2.ifBit (i := 5) ((hU 0 2 (by decide)).seq
    (hU 1 6 (by decide))) (hU 0 6 (by decide)))
  have e := fun (v : List Bool) => p2_loopFree (apW 9 v) (loopFree_apW _ _)
  have hE := (e [false]).seq ((hA 9 3 (by decide)).seq ((e [false,true,false,false]).seq (hA 9 6 (by decide))))
  have hF := (hU 4 16 (by decide)).seq ((hA 10 3 (by decide)).seq ((hA 10 6 (by decide)).seq
    ((hA 10 16 (by decide)).seq ((hA 9 10 (by decide)).seq ((hA 9 3 (by decide)).seq
    ((hA 9 4 (by decide)).seq ((e [true,true,false]).seq (hA 9 6 (by decide)))))))))
  exact ⟨_, _, hP.seq (hR.seq (P2.ifBlank (i := 4) hE hF))⟩

end Foundations.Cascade.Tape
