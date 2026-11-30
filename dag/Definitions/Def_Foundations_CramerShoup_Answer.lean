import Definitions.Def_Foundations_CramerShoup_Scan
import Definitions.Def_Foundations_CramerShoup_Pipeline

/-! # Checking the symmetric decryption answer

A returned word accepts only when it is exactly the encoding of the pair
consisting of the one-bit affirmative verdict and an allowed message.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.SchnorrM Foundations.DHM ElGamalM

namespace Move
variable {n : ℕ}

def equal (a b o : Fin 42) : Move n where
  block := ⟨.prim (.eq a b o), trivial, rfl, 1, by change 1 ≤ 1*(n+1); omega⟩
  act s := Function.update s o [decide (s a = s b)]
  ready _ := True
  law s _ := by simp [run_prim,Prim.apply]

def choose (j : Fin 42) (a b : Move n) : Move n where
  block := ⟨.ifBit j a.block.prog b.block.prog, ⟨a.block.loops,b.block.loops⟩,
    EtMM.cf_ifBit a.block.coins b.block.coins, a.block.weight+b.block.weight+1, by
      simp only [pcount,Nat.add_mul]; have := a.block.count; have := b.block.count; omega⟩
  act s := if hd (s j) then a.act s else b.act s
  ready s := if hd (s j) then a.ready s else b.ready s
  law s h := by
    rw [run_ifBit]
    split_ifs at h ⊢ <;> first | exact a.law s h | exact b.law s h

end Move
variable (C : CramerShoup.Comp)

def answerRead : Move (Nb C) :=
  (Move.copy 3 0).seq <| (Move.softRead 4 3 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 16 3 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 5 (MultiTapeTM.frame [true])).seq <| (Move.copy 6 16).seq <|
  (Move.write 5 6 (by decide)).seq (Move.equal 0 5 10)

def answerMsg (w : List Bool) := (scan (Nb C) (scan (Nb C) w).2).1

def answerPost : Prog 42 :=
  EtMM.msgChk (C.pC.msgLens.sort (· ≤ ·)) ⨾ .ifBit 10
    (.ifBit 28 (NumberKit.emitW 1 [true] ⨾ NumberKit.moveN 1 16 (Nb C)) (NumberKit.emitW 1 [false]))
    (NumberKit.emitW 1 [false])

def answerRoute : Route (Nb C) :=
  (answerRead C).block.seq {
    prog := answerPost C
    loops := ⟨EtMM.lf_msgChk _,⟨⟨lf_emitW _ _,ElG.lf_moveN _ _ _⟩,lf_emitW _ _⟩,lf_emitW _ _⟩
    coins := SchnorrImpl.cf_seq (EtMM.cf_msgChk _) (EtMM.cf_ifBit
      (EtMM.cf_ifBit (SchnorrImpl.cf_seq (NumberKit.coinFree_emitW _ _) (NumberKit.coinFree_moveN _ _ _))
        (NumberKit.coinFree_emitW _ _)) (NumberKit.coinFree_emitW _ _))
    weight := 30
    count := by
      have ht := EtMM.sum_le_encFinset C.pC.msgLens
      have hc : (encFinset C.pC.msgLens).length ≤ (pwC C).length := by
        simp [pwC,Cipher.paramsWord,Prog.encodeTuple_cons,Prog.encodeTuple_nil]; omega
      have hn : (pwC C).length ≤ Sz C := by unfold Sz; omega
      have h1 : 1 ≤ Sz C := by unfold Sz; omega
      simp only [answerPost,pcount,EtMM.pcount_msgChk,ElG.pcount_moveN,pcount_emitW,List.length_singleton,Nb]
      omega }

noncomputable def answerM := (answerRoute C).machine C

theorem answerRead_ok (w : List Bool) (hw : w.length ≤ Nb C) :
    (answerRead C).ready (inputStore 0 w) := by
  have h1 := width_le_Sz C
  have hs := scan_length (Nb C) w
  have ht := scan_length (Nb C) (scan (Nb C) w).2
  simp [answerRead,Move.seq,Move.copy,Move.softRead,Move.literal,Move.write,Move.equal,inputStore]
  <;> unfold Nb at * <;> omega

theorem answer_value (w : List Bool) (hw : w.length ≤ Nb C) :
    AE.decAnswerIn C.pC (dec2 w) =
      if w = encodeTuple [[true],answerMsg C w] ∧ (answerMsg C w).length ∈ C.pC.msgLens
      then true :: answerMsg C w else [false] := by
  classical
  by_cases he : ∃ xs : List (List Bool), xs.length = 2 ∧ encodeTuple xs = w
  · obtain ⟨xs,hl,rfl⟩ := he
    rcases xs with _ | ⟨v, _ | ⟨m, _ | ⟨a,as⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at hl <;> try omega
    have hlv : v.length < Nb C := by simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil] at hw; omega
    have hlm : m.length < Nb C := by simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil] at hw; omega
    have hm : answerMsg C (encodeTuple [v,m]) = m := by
      rw [answerMsg, Prog.encodeTuple_cons,scan_frame _ _ _ hlv, Prog.encodeTuple_cons,scan_frame _ _ _ hlm]
    rw [hm,dec2,show 2 = [v,m].length by rfl,decodeTuple_encodeTuple]
    simp [AE.decAnswerIn,AE.AcceptsMsg,AE.Accepts,Cipher.IsMsg,HasLen,encodeTuple_injective.eq_iff]
  · have hn : w ≠ encodeTuple [[true],answerMsg C w] := fun hh => he ⟨_,rfl,hh.symm⟩
    simp [dec2,decodeTuple,he,AE.decAnswerIn,AE.AcceptsMsg,AE.Accepts,hn]

theorem run_answerM (w : List Bool) (hw : w.length ≤ Nb C) :
    (answerM C).run w = PMF.pure (AE.decAnswerIn C.pC (dec2 w)) := by
  have hx : w.length ≤ nn C := by unfold nn; omega
  rw [answerM,Route.run_machine_le C _ hx,answerRoute,Route.seq,run_seq,
    (answerRead C).law _ (answerRead_ok C w hw)]
  let s := (answerRead C).act (inputStore 0 w)
  change PMF.pure (run (answerPost C) s 1) = _
  have hs : s 16 = answerMsg C w ∧ s 10 = [decide (w = encodeTuple [[true],answerMsg C w])]
      ∧ s 1 = [] ∧ s 26 = [] ∧ s 28 = [] := by
    simp [s,answerRead,Move.seq,Move.copy,Move.softRead,Move.literal,Move.write,Move.equal,inputStore,
      answerMsg,Prog.encodeTuple_cons,Prog.encodeTuple_nil]
  obtain ⟨hv,h10,h1,h26,h28⟩ := hs
  let s' := run (EtMM.msgChk (C.pC.msgLens.sort (· ≤ ·))) s
  obtain ⟨hchk,_,hother⟩ := EtMM.run_msgChk (C.pC.msgLens.sort (· ≤ ·)) s false h26 h28
  have e10 : s' 10 = [decide (w = encodeTuple [[true],answerMsg C w])] :=
    (hother _ (by decide) (by decide) (by decide) (by decide)).trans h10
  have e16 : s' 16 = answerMsg C w := (hother _ (by decide) (by decide) (by decide) (by decide)).trans hv
  have e1 : s' 1 = [] := (hother _ (by decide) (by decide) (by decide) (by decide)).trans h1
  have e28 : s' 28 = EtMM.flagW (decide ((answerMsg C w).length ∈ C.pC.msgLens)) := by
    simpa [hv] using hchk
  have hm : (answerMsg C w).length ≤ Nb C := (scan_length _ _).1.trans ((scan_length _ w).2.trans hw)
  rw [answerPost,run_seq,answer_value C w hw]
  change PMF.pure (run _ s' 1) = _
  simp only [run_ifBit, e10, e28, hd_cons, decide_eq_true_eq]
  by_cases ha : w = encodeTuple [[true],answerMsg C w]
  · have ea : (w = encodeTuple [[true],answerMsg C w]) = True := propext (iff_true_intro ha)
    by_cases hb : (answerMsg C w).length ∈ C.pC.msgLens <;>
      simp [ea,hb,EtMM.flagW,run_seq,NumberKit.run_emitW,NumberKit.run_moveN (o := (1 : Fin 42)) (x := 16) (by decide),
        e1,e16,List.take_of_length_le hm,hd]
  · simp [ha,NumberKit.run_emitW,e1]

theorem deterministic_answer : (answerM C).Deterministic := Route.deterministic C _
theorem bounded_answer : Bounded (fun C _ => answerM C) := by
  refine ⟨KMX,4,fun C t => Route.cost C t _ ?_⟩
  simp only [answerRoute,answerRead,Move.seq,Move.copy,Move.softRead,Move.literal,Move.write,Move.equal,
    Route.seq,Route.copy,Route.read,Route.literal,Route.write]; decide

end Foundations.CSM
