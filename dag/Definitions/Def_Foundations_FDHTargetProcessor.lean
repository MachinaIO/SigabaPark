import Definitions.Def_Foundations_FDHNativeCost

/-! # Target-specific reply processing for the TDP inverter
A public query at the selected coordinate receives the raw planted image.
A signature request there receives the empty string. Other requests pass
through the original FDH processor on their original raw word and message. -/
namespace Foundations.FDHTargetProcessor
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ROM
open GGMHM GlueP ElGamalM FDHImageProcessor

def branch (pub : Bool) : Prog 42 :=
  (if pub then .prim (.copy 6 1) else .prim (.clear 6)) ⨾ .prim (.cons 6 true)
def mark (pub : Bool) (m : Word) (B : ℕ) : Prog 42 :=
  putW 3 m ⨾ .prim (.eq 2 3 4) ⨾
    (.ifBit 4 (branch pub) (.prim (.clear 6))) ⨾
    frmL 5 B [1,2] ⨾ frmL 41 (4*B+2) [5,6]
def finish : Prog 42 :=
  .ifBlank 2 (.prim (.copy 41 1)) (.prim (.tail 2) ⨾ .prim (.copy 41 2))

def saved (pub : Bool) (m raw q : Word) := if q=m then true::(if pub then raw else []) else []
noncomputable def machine (pub : Bool) (m : Word) (B : ℕ) (N : Machine) :=
  Carry.carry (parser (mark pub m B) B) N (parser finish (N.time+B+1)) (16*B+12)

theorem preFlags (pub : Bool) (m : Word) (B : ℕ) : (mark pub m B).LoopFree ∧ (mark pub m B).CoinFree := by
  cases pub <;> refine ⟨by simp [mark,branch,LoopFree,loopFree_putW,lf_frmL],?_⟩ <;>
    simp only [mark,branch,Bool.true_eq,Bool.false_eq_true,ite_false,ite_true,CoinFree,coinFreeB,Bool.and_eq_true] <;>
    exact by repeat' first | constructor | exact coinFree_putW .. | exact cf_frmL .. | trivial

theorem front (pub : Bool) (m raw q : Word) (B : ℕ) (hr : raw.length≤B) (hq : q.length≤B) :
    (parser (mark pub m B) B).run (encodeTuple [raw,q]) =
      PMF.pure (encodeTuple [encodeTuple [raw,q],saved pub m raw q]) := by
  rw [parse _ (preFlags ..) _ _ _ hr hq]
  simp only [mark,run_seq,run_putW,run_prim,Prim.apply,run_ifBit]
  by_cases eq : q=m <;> cases pub <;>
    simp [ld,updApp,hd,eq,branch,saved,run_seq,run_prim,Prim.apply] <;>
    rw [run_frmL_full 5 B [1,2] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp_all)] <;>
    rw [run_frmL 41 (4*B+2) [5,6] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp_all [clrL,GGM.length_encodeTuple'] <;> omega)] <;>
    simp_all [clrL]

theorem back (n : ℕ) (w s : Word) (hw : w.length≤n) (hs : s.length≤n) :
    (parser finish n).run (encodeTuple [w,s]) = PMF.pure (if s=[] then w else s.tail) := by
  rw [parse _ (show finish.LoopFree ∧ finish.CoinFree from ⟨⟨trivial,trivial,trivial⟩,rfl⟩) _ _ _ hw hs]
  simp only [finish,run_ifBlank,ld,updApp,run_prim,Prim.apply,run_seq]
  by_cases e : s=[] <;> simp [e]
theorem law (pub : Bool) (m raw q : Word) (B : ℕ) (N : Machine) (hr : raw.length≤B) (hq : q.length≤B) :
    (machine pub m B N).run (encodeTuple [raw,q]) =
      if q=m then PMF.pure (if pub then raw else []) else N.run (encodeTuple [raw,q]) := by
  let S := saved pub m raw q
  have hs : S.length≤B+1 := by dsimp [S,saved];split <;> cases pub <;> simp_all
  have fit : (Turing.MultiTapeTM.frame (encodeTuple [raw,q])++encodeTuple [S]).length≤16*B+12 := by
    simp [GGM.length_encodeTuple',Turing.MultiTapeTM.length_frame];omega
  rw [machine,Carry.run_carry_tuple _ _ _ _ _ _ [S] (front pub m raw q B hr hq) fit]
  have eq : (N.run (encodeTuple [raw,q])).bind (fun w => (parser finish (N.time+B+1)).run (encodeTuple [w,S])) =
      (N.run (encodeTuple [raw,q])).map (fun w => if S=[] then w else S.tail) := by
    rw [←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro w hw
    exact back _ _ _ ((ElGamalM.length_le_time_of_mem _ _ _ hw).trans (by omega)) (by omega)
  rw [eq]
  by_cases same : q=m
  · cases pub <;> simp [same,S,saved,show (fun _ : Word => raw)=Function.const Word raw from rfl,
      show (fun _ : Word => ([] : Word))=Function.const Word [] from rfl,PMF.map_const]
  · simp only [S,saved,if_neg same,ite_true]
    exact PMF.map_id _
end Foundations.FDHTargetProcessor
