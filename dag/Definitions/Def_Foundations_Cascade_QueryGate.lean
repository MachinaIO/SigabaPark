import Definitions.Def_Foundations_Cascade_HistoryScan
import Definitions.Def_Foundations_NMAC_QueryCheck

/-! # Cascade query validation before any cache mutation

A blank, malformed, overlong, or prefix-conflicting query is rejected. The
answer flag is blank for an accepted query, including a repeated query.
-/
namespace Foundations.Cascade.QueryGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM GlueP HistoryScan
open NMAC.QueryCheck

def accepted (p : PrefixFreePRF.Params) (q : Word) (st : PfTab) :=
  ∃ xs, q=encodeTuple xs ∧ Acc p st xs

def words (st : PfTab) := st.map fun e => encodeTuple e.1

theorem accepted_iff (p : PrefixFreePRF.Params) (q : Word) (st : PfTab) :
    accepted p q st ↔ q ≠ [] ∧ valid p.blockLen p.maxBlocks q = true ∧
      ¬ ∃ y∈words st,PrefixTest.conflict q y := by
  rw [valid_iff]
  constructor
  · rintro ⟨xs,rfl,hn,hi,hp⟩
    refine ⟨fun h => hn (encodeTuple_injective (h.trans (show []=encodeTuple [] from rfl))),
      ⟨xs,hi.1,hi.2,rfl⟩,?_⟩
    rintro ⟨y,hy,hc⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
    exact (PrefixTest.encoded_conflict _ _ |>.mp hc).elim (hp e he).1 (hp e he).2
  · rintro ⟨hn,⟨xs,hl,hw,rfl⟩,hc⟩
    refine ⟨xs,rfl,(fun h => hn (by rw [h];rfl)),⟨hl,hw⟩,?_⟩
    intro e he
    have h : ¬ (PrefixFreePRF.ProperPrefix xs e.1 ∨ PrefixFreePRF.ProperPrefix e.1 xs) :=
      fun h => hc ⟨_,List.mem_map_of_mem he,(PrefixTest.encoded_conflict _ _).mpr h⟩
    tauto

def reject : Prog 42 := .prim (.clear 41) ⨾ .prim (.snoc 41 true)
def program (n ell m t : ℕ) : Prog 42 :=
  .ifBlank 10 reject (.prim (.copy 3 10) ⨾ .prim (.clear 9) ⨾ checkP n ell ⨾
    .ifBlank 9 (HistoryScan.loop m t) reject)

open Classical in
theorem run_program (p : PrefixFreePRF.Params) (m t : ℕ) (q : Word) (st : PfTab) (s : Store 42)
    (hq : s 10=q) (hr : s 12=encodeTuple (words st)) (hd : s 8=[])
    (ht : st.length ≤ t) (hw : ∀ y∈words st,y.length ≤ m) :
    run (program p.blockLen p.maxBlocks m t) s 41 = PrefixTest.flag (¬ accepted p q st) := by
  classical
  rw [program,run_ifBlank,hq]
  by_cases h : q=[]
  · simp [h,reject,run_seq,run_prim,Prim.apply,PrefixTest.flag,accepted_iff]
  rw [if_neg h]
  simp only [run_seq,run_prim,Prim.apply,hq]
  change run (.ifBlank 9 (HistoryScan.loop m t) reject)
    (run (checkP p.blockLen p.maxBlocks) (view s (some q))) 41 = _
  rw [run_checkP,run_ifBlank]
  cases hh : valid p.blockLen p.maxBlocks q with
  | false => simp [hh,view,reject,run_seq,run_prim,Prim.apply,accepted_iff,PrefixTest.flag]
  | true =>
    simp only [Option.any_some,hh,ite_true,view,Function.update_self]
    rw [HistoryScan.run_loop m t _ q (words st) (by simp [hq]) (by simp [hr]) (by simp [hd])
      (by simpa [words] using ht) hw]
    simp [PrefixTest.flag,accepted_iff,h,hh]

theorem program_lf (n ell m t : ℕ) : (program n ell m t).LoopFree :=
  ⟨⟨trivial,trivial⟩,trivial,trivial,check_lf ..,HistoryScan.lf_loop ..,trivial,trivial⟩

theorem program_cf (n ell m t : ℕ) : (program n ell m t).CoinFree := by
  have hc := check_cf n ell
  have hl := HistoryScan.cf_loop m t
  simp_all [program,reject,Prog.CoinFree,Prog.coinFreeB]

noncomputable def machine (p : PrefixFreePRF.Params) (m t : ℕ) :=
  parseM [10,12] (program p.blockLen p.maxBlocks m t) (cap m t+1) (cap m t)

open Classical in
theorem run_machine (p : PrefixFreePRF.Params) (m t : ℕ) (q : Word) (st : PfTab)
    (hq : q.length ≤ m) (ht : st.length ≤ t) (hw : ∀ y∈words st,y.length ≤ m) :
    (machine p m t).run (encodeTuple [q,encodeTuple (words st)]) =
      PMF.pure (PrefixTest.flag (¬ accepted p q st)) := by
  have hy := (Glue.length_encodeTuple_le (words st) m hw).trans
    (Nat.mul_le_mul_right _ (show (words st).length ≤ t by simpa [words] using ht))
  have hn : (encodeTuple [q,encodeTuple (words st)]).length ≤ cap m t := by
    rw [PRFMAC.length_two]; unfold cap; omega
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (program_lf ..) (program_cf ..) _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro w (rfl|rfl) <;> unfold cap <;> omega) hn,
    run_program p m t q st _ rfl rfl rfl ht hw]

theorem cost_machine (p : PrefixFreePRF.Params) (m t : ℕ) : (machine p m t).cost ≤ GGMHM.KM *
    (cap m t+2*(8*(cap m t+1)+2)+(p.maxBlocks*(10*p.blockLen+11)+
      t*(8*(m+1)+m*pcount PrefixTest.stepP+pcount PrefixTest.endP+8)+13)+2)^2 := by
  apply (cost_parseM_le _ (program_lf ..) _ _).trans
  simp [program,reject,pcount,check_count,HistoryScan.count_loop]
  apply le_of_eq; ring

end Foundations.Cascade.QueryGate
