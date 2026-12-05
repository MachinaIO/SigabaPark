import Definitions.Def_Foundations_PKEHeaderEncCall

/-! Save a forwarded encryption answer in both replay indices and return the
whole ciphertext, even when the answer is empty. -/
namespace Foundations.PKE.HeaderEncCall
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib ElGamalM EtMR
open HeaderDriver HeaderGate HeaderReplay
open AuthenticatedHeader (Log)

def restore (N : ℕ) : Prog 42 :=
  .prim (.copy 9 2) ⨾ .prim (.clear 2) ⨾ .prim (.cons 0 false) ⨾
  frmN 2 0 N ⨾ frmN 2 9 N ⨾ frmN 2 8 N ⨾ .prim (.copy 1 37) ⨾ keepP [1,2]

theorem restore_law (N : ℕ) (pk c : Word) (L : Log) (s : Store 42)
    (h0 : s 0=pairLog L) (h2 : s 2=cipherLog L) (h8 : s 8=pk) (h37 : s 37=c)
    (hN : (stateWord (pk,L)).length≤N) :
    (restore N).run s=lv c (stateWord (pk,L)) := by
  let a := false::pairLog L
  have he : stateWord (pk,L) = MultiTapeTM.frame a ++ (MultiTapeTM.frame (cipherLog L) ++ (MultiTapeTM.frame pk ++ [])) := rfl
  rw [he] at hN
  simp only [List.length_append,length_frame,List.length_nil] at hN
  simp only [restore,run_seq,run_prim,Prim.apply]
  rw [run_frmN (o:=2) (a:=0) (by decide) _ _ (by simp [h0];simp [a] at hN;omega),
    run_frmN (o:=2) (a:=9) (by decide) _ _ (by simp [h2];omega),
    run_frmN (o:=2) (a:=8) (by decide) _ _ (by simp [h8];omega)]
  funext i
  rw [run_keepP]
  by_cases hi : i=1 <;> by_cases hj : i=2 <;>
    simp_all [lv,a,List.append_assoc]

def arrange : Prog 42 :=
  .prim (.copy 0 6) ⨾ .prim (.copy 2 7) ⨾ .prim (.copy 1 37) ⨾ .prim (.copy 3 19)

def save (N C D : ℕ) : Prog 42 := readP N ⨾ arrange ⨾ recordP C D ⨾ restore N

theorem save_law (N C D : ℕ) (pk c d req : Word) (L : Log) (hc : c.length≤C) (hd : d.length≤D)
    (hN : (stateWord (pk,L)).length≤N) (hR : (stateWord (pk,L++[(c,d)])).length≤N) :
    (save N C D).run (Function.update (staged (stateWord (pk,L)) d req C) 37 c)=
      lv c (stateWord (pk,L++[(c,d)])) := by
  let s := Function.update (staged (stateWord (pk,L)) d req C) 37 c
  let v := loaded s pk L
  let z := arrange.run v
  have eq : (readP N).run s=v := read_law _ _ _ _ (by simp [s,staged,lv]) (by simp [s,staged,lv])
    (by simp [s,staged,lv]) (by simp [s,staged,lv]) (by simp [s,staged,lv]) hN
  have h (j : Fin 42) : z j =
      if j=3 then d else if j=1 then c else if j=2 then cipherLog L else if j=0 then pairLog L else v j := by
    simp only [z,arrange,run_seq,run_prim,Prim.apply]
    by_cases h3 : j=3 <;> by_cases h1 : j=1 <;> by_cases h2 : j=2 <;> by_cases h0 : j=0 <;>
      simp_all [v,loaded,s,staged,lv]
  have hr := record_law C D L c d z hc hd (by simp [h]) (by simp [h]) (by simp [h]) (by simp [h])
  have keep (j : Fin 42) (hj : j=8 ∨ j=37) : (recordP C D).run z j=z j := by
    rcases hj with hj|hj <;> subst j <;> simp only [recordP,run_seq,run_prim,Prim.apply] <;>
      repeat' rw [ElGamalE.run_frmN_other (by decide) (by decide)]
    all_goals simp
  change (save N C D).run s=_
  simp only [save,run_seq,eq]
  exact restore_law N pk c _ ((recordP C D).run z) hr.1 hr.2
    (by rw [keep 8 (by simp),h];simp [v,loaded]) (by rw [keep 37 (by simp),h];simp [v,loaded,s]) hR

theorem save_flags (N C D : ℕ) : (save N C D).LoopFree ∧ (save N C D).CoinFree := by
  have lr : (restore N).LoopFree :=
    ⟨trivial,trivial,trivial,lf_frmN ..,lf_frmN ..,lf_frmN ..,trivial,lf_keepP _⟩
  have cr : (restore N).CoinFree := cf_seq2 rfl (cf_seq2 rfl (cf_seq2 rfl (cf_seq2 (cf_frmN ..)
    (cf_seq2 (cf_frmN ..) (cf_seq2 (cf_frmN ..) (cf_seq2 rfl (cf_keepP _)))))))
  exact ⟨⟨(read_flags ..).1,⟨trivial,trivial,trivial,trivial⟩,(record_flags ..).1,lr⟩,
    cf_seq2 (read_flags ..).2 (cf_seq2 (by rfl) (cf_seq2 (record_flags ..).2 cr))⟩

end Foundations.PKE.HeaderEncCall
