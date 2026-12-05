import Definitions.Def_Foundations_FSTripleNormalize

/-! Total bounded decoder of the 4 fields of a salted dealer transcript. Noncanonical frames and trailing bits yield the protocol decoder’s empty fields. -/
namespace Foundations.ThresholdVESSNormalizeTranscript
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM GlueP ElGamalM GGMHM
abbrev W := List Bool
def fields (w : W) := [unframe w,unframe (dropFrame (w)),unframe (dropFrame (dropFrame (w))),unframe (dropFrame (dropFrame (dropFrame (w))))]
def code (n : ℕ) : Prog 42 :=
  .prim (.copy 1 0) ⨾ rdN 2 0 39 (n+1) ⨾ rdN 3 0 39 (n+1) ⨾ rdN 4 0 39 (n+1) ⨾ rdN 5 0 39 (n+1) ⨾ 
  frmL 8 n [2,3,4,5] ⨾ .prim (.eq 8 1 9) ⨾ .ifBit 9 (.prim (.copy 41 1)) (putW 41 (encodeTuple (List.replicate 4 [])))
noncomputable def machine (n : ℕ) := boundedM (code n) n
theorem flags (n : ℕ) : (code n).LoopFree ∧ (code n).CoinFree := by
  have f2 := cf_rdN (2 : Fin 42) 0 39 (n+1)
  have f3 := cf_rdN (3 : Fin 42) 0 39 (n+1)
  have f4 := cf_rdN (4 : Fin 42) 0 39 (n+1)
  have f5 := cf_rdN (5 : Fin 42) 0 39 (n+1)
  have fr := cf_frmL (8 : Fin 42) n [2,3,4,5]
  have g : (putW (41 : Fin 42) (encodeTuple (List.replicate 4 []))).CoinFree := by unfold CoinFree;decide
  simp only [CoinFree] at *
  simp only [List.replicate_succ,List.replicate_zero] at g
  simp [code,LoopFree,coinFreeB,lf_rdN,lf_frmL,loopFree_putW,fr,g,f2,f3,f4,f5]
theorem canonical (w : W) :
    encodeTuple (decodeTuple 4 w)=if encodeTuple (fields w)=w then w else encodeTuple (List.replicate 4 []) := by
  split
  · rename_i eq
    rw [←eq,show 4=(fields w).length from rfl,decodeTuple_encodeTuple]
  · rename_i ne
    have bad : ¬ ∃ xs : List W,xs.length=4 ∧ encodeTuple xs=w := by
      rintro ⟨xs,h,rfl⟩
      rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,es⟩⟩⟩⟩⟩ <;> simp_all [fields,encodeTuple_cons,encodeTuple_nil]
    simp [decodeTuple,bad,List.replicate_succ]
theorem law (n : ℕ) (w : W) (len : w.length≤n) :
    (machine n).run w=PMF.pure (encodeTuple (decodeTuple 4 w)) := by
  rw [machine,run_boundedM _ (flags ..).1 (flags ..).2,List.take_of_length_le (by omega : w.length≤n+1),canonical]
  simp only [code,run_seq,run_prim]
  have d0 := HashSignS.length_dropFrame_le (w)
  have h0 := FSTripleNormalize.head_le (w)
  have d1 := HashSignS.length_dropFrame_le (dropFrame (w))
  have h1 := FSTripleNormalize.head_le (dropFrame (w))
  have d2 := HashSignS.length_dropFrame_le (dropFrame (dropFrame (w)))
  have h2 := FSTripleNormalize.head_le (dropFrame (dropFrame (w)))
  have d3 := HashSignS.length_dropFrame_le (dropFrame (dropFrame (dropFrame (w))))
  have h3 := FSTripleNormalize.head_le (dropFrame (dropFrame (dropFrame (w))))
  rw [HashSignS.run_rdN_gen (o:=2) (x:=0) (d:=39) (by decide) (by decide) (by decide) _ _ (by simp [Prim.apply,inputStore]) (by simp [Prim.apply,inputStore];omega)]
  rw [HashSignS.run_rdN_gen (o:=3) (x:=0) (d:=39) (by decide) (by decide) (by decide) _ _ (by simp [Prim.apply,inputStore]) (by simp [Prim.apply,inputStore];omega)]
  rw [HashSignS.run_rdN_gen (o:=4) (x:=0) (d:=39) (by decide) (by decide) (by decide) _ _ (by simp [Prim.apply,inputStore]) (by simp [Prim.apply,inputStore];omega)]
  rw [HashSignS.run_rdN_gen (o:=5) (x:=0) (d:=39) (by decide) (by decide) (by decide) _ _ (by simp [Prim.apply,inputStore]) (by simp [Prim.apply,inputStore];omega)]
  rw [run_frmL_full 8 n [2,3,4,5] _ (by decide) (by decide) (by
    intro j hj;simp at hj;rcases hj with rfl|rfl|rfl|rfl <;> simp [Prim.apply,inputStore] <;> omega)]
  by_cases e : encodeTuple (fields w)=w <;>
    simp (config:={decide:=true}) [run_ifBit,run_prim,Prim.apply,inputStore,clrL,fields,run_putW,hd] at e ⊢ <;> simp [e]

theorem cost (n : ℕ) : (machine n).cost≤(KM + 6*3^42*65*241)*(150*(n+1))^2 := by
  apply (cost_boundedM_le _ (flags n).1 _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [code,pcount,pcount_rdN,pcount_frmL,pcount_putW,List.replicate_succ,GGM.length_encodeTuple'];omega
end Foundations.ThresholdVESSNormalizeTranscript
