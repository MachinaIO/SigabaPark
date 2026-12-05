import Definitions.Def_Foundations_ThresholdBLSProductTape

/-! Compile a matrix of public factors into jobs for a common product machine. Each row starts from the same runtime coalition bitmap. -/
namespace Foundations.ThresholdBLSProductQueue
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing Cslib NumberKit
open ThresholdBLSMaskChoice (Entry W)
def framed (r : Entry) : Entry := (frameBody r.1,frameBody r.2)
def program : List (List Entry) → Prog 20
  | [] => nop 1
  | row::rs => .prim (.copy 0 3) ⨾ ThresholdBLSMaskChoice.prog (row.map framed) ⨾
      emitW 1 [false] ⨾ program rs
noncomputable def machine (n : ℕ) (rs : List (List Entry)) :=
  (.prim (.copy 3 0) ⨾ program rs : Prog 20).toMachine 0 1 n

theorem framed_select (xs : List Entry) (bs : W) :
    ThresholdBLSMaskChoice.select (xs.map framed) bs=frameBody (ThresholdBLSMaskChoice.select xs bs) := by
  induction xs generalizing bs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨x,y⟩
    cases bs with
    | nil => rfl
    | cons b bs => cases b <;> simp [framed,ThresholdBLSMaskChoice.select,frameBody] at ih ⊢ <;> exact ih bs

theorem keep (xs : List Entry) (s : Store 20) : run (ThresholdBLSMaskChoice.prog xs) s 3=s 3 := by
  induction xs generalizing s with
  | nil => simp [ThresholdBLSMaskChoice.prog]
  | cons r xs ih =>
    rcases r with ⟨x,y⟩
    simp [ThresholdBLSMaskChoice.prog,run_seq,ih,run_ifBit,run_emitW,run_prim,Prim.apply]
    split <;> simp [run_emitW]

theorem exec (rs : List (List Entry)) (bs : W) (h : ∀ r∈rs,r.length=bs.length) (s : Store 20) (hs : s 3=bs) :
    run (program rs) s 1=s 1++encodeTuple (rs.map (fun r => ThresholdBLSMaskChoice.select r bs)) := by
  induction rs generalizing s with
  | nil => simp [program,encodeTuple_nil]
  | cons r rs ih =>
    let a := run (.prim (.copy 0 3) : Prog 20) s
    let b := run (ThresholdBLSMaskChoice.prog (r.map framed)) a
    let c := run (emitW 1 [false]) b
    have hc : c 3=bs := by simp [c,b,a,run_emitW,keep,run_prim,Prim.apply,hs]
    have out := ThresholdBLSMaskChoice.exec (r.map framed) bs (by simp [h _ (.head _)]) a
      (by simp [a,run_prim,Prim.apply,hs])
    change run (program rs) c 1=_
    rw [ih (fun j hj => h j (.tail _ hj)) c hc]
    have h1 : c 1=(a 1++frameBody (ThresholdBLSMaskChoice.select r bs))++[false] := by
      change (run (emitW 1 [false]) b) 1=_
      simp only [run_emitW];simp [b,out,framed_select]
    rw [h1]
    simp only [a,run_prim,Prim.apply,List.map_cons,encodeTuple_cons,frame_eq]
    simp [List.append_assoc]

def size (rs : List (List Entry)) := (rs.map (fun r => ThresholdBLSMaskChoice.size (r.map framed)+10)).sum

theorem flags (rs : List (List Entry)) : (program rs).LoopFree ∧ (program rs).CoinFree ∧ (program rs).pcount≤size rs+1 := by
  induction rs with
  | nil => exact ⟨trivial,rfl,by simp [size,program,pcount,nop]⟩
  | cons r rs ih =>
    have a := ThresholdBLSMaskChoice.flags (r.map framed)
    have b := ThresholdBLSMaskChoice.count (r.map framed)
    exact ⟨⟨trivial,a.1,DHM.lf_emitW ..,ih.1⟩,by
      simp only [program,CoinFree,coinFreeB,Bool.true_and,Bool.and_eq_true]
      exact ⟨a.2,coinFree_emitW ..,ih.2.1⟩,by
      have hh := ih.2.2
      simp only [program,pcount,DHM.pcount_emitW,size,List.map_cons,List.sum_cons,List.length_cons,List.length_nil] at hh ⊢
      omega⟩

theorem law (rs : List (List Entry)) (bs : W) (n : ℕ) (hn : bs.length≤n) (h : ∀ r∈rs,r.length=bs.length) :
    (machine n rs).run bs=PMF.pure (encodeTuple (rs.map (fun r => ThresholdBLSMaskChoice.select r bs))) := by
  have f := flags rs
  have lf : (.prim (.copy 3 0) ⨾ program rs : Prog 20).LoopFree := ⟨trivial,f.1⟩
  rw [machine,run_toMachine _ (ElGamalM.wf_of_lf _ lf) _ _ _ _ hn,
    law_eq_run_of_coinFree _ (by simpa [CoinFree,coinFreeB] using f.2.1),PMF.pure_map]
  apply congrArg PMF.pure
  simp only [run_seq]
  rw [exec rs bs h _ (by simp [run_prim,Prim.apply,inputStore])]
  simp [run_prim,Prim.apply,inputStore]

theorem cost (n : ℕ) (rs : List (List Entry)) :
    (machine n rs).cost ≤ 1000000000000000000*(n+(size rs+2)+10)^3 := by
  apply PrimeShamirTape.compiled
  apply SubsetSumVerifyTape.loopFits
  · exact ⟨trivial,(flags rs).1⟩
  · have h := (flags rs).2.2
    simp only [pcount];omega

end Foundations.ThresholdBLSProductQueue
