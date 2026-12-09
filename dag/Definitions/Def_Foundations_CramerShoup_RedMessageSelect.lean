import Definitions.Def_Foundations_CramerShoup_RedAEGate

/-! # Selecting a legal left or right message for local encryption -/
namespace Foundations.CSM.MessageSelect
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing EtMR EtMM ElGamalM
variable (C : CramerShoup.Comp)

def lengths : Prog 42 := .prim (.copy 4 16) ⨾ .prim (.copy 5 17) ⨾ .prim (.carry EtMR.zeroOp 4 4) ⨾
  .prim (.carry EtMR.zeroOp 5 5) ⨾ .prim (.eq 4 5 6)

def source (b : Bool) : Fin 42 := if b then 17 else 16

def emit (N : ℕ) (b : Bool) : Prog 42 :=
  .ifBit 13 (.ifBit 6 (frmN 1 (source b) N) (.nop 1)) (.nop 1)

noncomputable def parser (b : Bool) : Route (Nb C) where
  prog := parseP (Nb C) (encFinset C.p.msgLens).length (C.p.msgLens.sort (· ≤ ·)) ⨾ lengths ⨾ emit (Nb C) b
  loops := ⟨lf_parseP ..,⟨trivial,trivial,trivial,trivial,trivial⟩,⟨lf_frmN ..,trivial⟩,trivial⟩
  coins := cf_seq2 (cf_parseP ..) (cf_seq2 (show lengths.CoinFree from rfl)
    (EtMM.cf_ifBit (EtMM.cf_ifBit (cf_frmN ..) (cf_nop _)) (cf_nop _)))
  weight := 100
  count := by
    have h := pcount_parseP (Nb C) (encFinset C.p.msgLens).length (C.p.msgLens.sort (· ≤ ·))
    have ht := sum_le_encFinset C.p.msgLens
    simp only [lengths,emit,pcount,pcount_frmN,pcount_nop42]
    unfold Nb Sz at *; omega

theorem bounded (b : Bool) : Bounded (fun C _ => Route.machine C (parser C b)) :=
  ⟨KMX,4,fun C t => Route.cost C t _ (by change 100 ≤ 1000; decide)⟩

noncomputable def chosen (b : Bool) (r : Option (List Bool × List Bool)) :=
  if r.isSome ∧ (outC r).length = (outT r).length then MultiTapeTM.frame (if b then outT r else outC r) else []

theorem chosen_law (p : Cipher.Params) (b : Bool) (x : List Bool) :
    chosen b (parseW (encFinset p.msgLens).length p.msgLens x) =
      ((CPACipher.lorPair p b x).map MultiTapeTM.frame).getD [] := by
  unfold chosen parseW CPACipher.lorPair
  rcases decodeArgs 2 x with _ | ⟨_ | ⟨m, _ | ⟨n, _ | tail⟩⟩⟩ <;> try rfl
  by_cases hm : m.length ∈ p.msgLens
  · by_cases he : m.length = n.length
    · have hn : n.length ∈ p.msgLens := he ▸ hm
      have hl := le_length_encFinset hn
      simp [Cipher.IsMsg,HasLen,hm,hn,hl,he,outC,outT]
    · by_cases hl : n.length ≤ (encFinset p.msgLens).length <;> simp [Cipher.IsMsg,HasLen,hm,he,hl,outC,outT]
  · simp [Cipher.IsMsg,HasLen,hm,outC,outT]

theorem output (b : Bool) (x : List Bool) (hx : x.length < Nb C) :
    ((parser C b).machine C).run (MultiTapeTM.frame x) =
      PMF.pure (chosen b (parseW (encFinset C.p.msgLens).length C.p.msgLens x)) := by
  let s := inputStore (0 : Fin 42) (MultiTapeTM.frame x)
  let r := parseW (encFinset C.p.msgLens).length C.p.msgLens x
  let s' := run (parseP (Nb C) (encFinset C.p.msgLens).length (C.p.msgLens.sort (· ≤ ·))) s
  have hi : (MultiTapeTM.frame x).length ≤ nn C := by rw [length_frame]; unfold nn; omega
  obtain ⟨h13,h16,h17,other⟩ := run_parseP (Nb C) (encFinset C.p.msgLens).length C.p.msgLens x s (by simp [s,inputStore]) hx
    (by intro j h _; simp [s,inputStore,Function.update_of_ne (show j ≠ 0 by rintro rfl; simp at h)])
  let z := run lengths s'
  have hpres (j : Fin 42) (h4 : j ≠ 4) (h5 : j ≠ 5) (h6 : j ≠ 6) : z j = s' j := by
    simp [z,lengths,run_seq,run_prim,Prim.apply,Function.update_apply,h4,h5,h6]
  change s' 13 = outF r at h13
  have hs1 : s' 1 = s 1 := other 1 (by decide) (by decide)
  have hf : hd (z 13) = r.isSome := by rw [hpres 13 (by decide) (by decide) (by decide),h13]; simp [outF,r]
  have he : hd (z 6) = decide ((outC r).length = (outT r).length) := by
    simp [z,lengths,run_seq,run_prim,Prim.apply,carryOp_zeroOp,s',h16,h17,r,hd_cons]
  have h₁ : z 1 = [] := by rw [hpres 1 (by decide) (by decide) (by decide),hs1]; simp [s,inputStore]
  have hsrc : z (source b) = (if b then outT r else outC r) := by
    cases b <;> simp only [source,Bool.false_eq_true,ite_true,ite_false] <;> rw [hpres _ (by decide) (by decide) (by decide)] <;> assumption
  have hsz : (z (source b)).length ≤ Nb C := by
    rw [hsrc]
    cases hr : r with
    | none => cases b <;> simp [outC,outT]
    | some p =>
      obtain ⟨hword,hm,hn⟩ := parseW_some.mp hr
      have h := le_length_encFinset hm
      have hl : (encFinset C.p.msgLens).length ≤ Nb C := by unfold Nb Sz; omega
      cases b <;> simp [outC,outT] <;> omega
  rw [Route.run_machine_le C _ hi]
  change PMF.pure (run (emit (Nb C) b) z 1) = PMF.pure (chosen b r)
  simp only [emit,run_ifBit,hf,he,decide_eq_true_eq,chosen]
  cases hb : r.isSome <;> by_cases hm : (outC r).length = (outT r).length <;>
    simp only [hb,hm,Bool.false_eq_true,true_and,false_and,and_true,and_false,ite_false,ite_true,run_nop,h₁]
  rw [run_frmN (show (1 : Fin 42) ≠ source b by cases b <;> decide) _ _ hsz]
  simp [h₁,hsrc,Function.update_of_ne (show (1 : Fin 42) ≠ source b by cases b <;> decide)]

end Foundations.CSM.MessageSelect
