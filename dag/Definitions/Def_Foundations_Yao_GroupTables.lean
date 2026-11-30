import Definitions.Def_Foundations_Yao_GarblePack

/-! Regroup the row machine's masked outputs into the nested table codec.
Each table has four fixed-width rows; its payload is the concatenation of
their four frames. -/

namespace Foundations.Yao.GroupTables

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM
open Foundations.GlueP Foundations.ElGamalM GGMHM Garbling

def tableBits (n : ℕ) := 4*(2*n+1)
def rows (n m : ℕ) : Prog 42 := rep 8 (mvL 4 0 (tableBits n) ⨾ frmN 8 4 (tableBits n)) m

theorem run_rows (n : ℕ) (tabs : List (List Bool)) (s : Store 42)
    (ht : ∀ t ∈ tabs, t.length = tableBits n) (h0 : s 0 = tabs.flatten) (h4 : s 4 = []) :
    run (rows n tabs.length) s = Function.update (Function.update s 0 []) 8 (s 8 ++ encodeTuple tabs) := by
  induction tabs generalizing s with
  | nil =>
    have hs : s 0 = [] := h0
    simp only [List.length_nil,rows,rep,run_nop,Prog.encodeTuple_nil,List.append_nil]
    rw [show Function.update s 0 [] = s by rw [← hs,Function.update_eq_self],Function.update_eq_self]
  | cons t ts ih =>
    have hl := ht t (by simp)
    let u := Function.update (Function.update s (4 : Fin 42) t) 0 ts.flatten
    let v := Function.update (Function.update u (8 : Fin 42) (s 8 ++ frame t)) 4 []
    have hm : run (mvL 4 0 (tableBits n)) s = u := by
      rw [run_mvL (by decide)];simp [u,h0,h4,← hl]
    have hf : run (frmN 8 4 (tableBits n)) u = v := by
      rw [run_frmN (by decide) _ _ (by simp [u,hl])]
      simp [v,u]
    change run ((mvL 4 0 (tableBits n) ⨾ frmN 8 4 (tableBits n)) ⨾ rows n ts.length) s = _
    rw [run_seq,run_seq,hm,hf,ih v (fun t h => ht _ (by simp [h])) (by simp [v,u]) (by simp [v])]
    funext q
    by_cases a : q = 8
    · subst q; simp [v,Prog.encodeTuple_cons,List.append_assoc]
    by_cases b : q = 0
    · subst q; simp
    by_cases c : q = 4
    · subst q; simp [v,h4]
    · simp [a,b,c,v,u]

def program (n m B : ℕ) : Prog 42 :=
  rdL 0 12 (B+1) [1,2] ⨾ rows n m ⨾ frmL 41 B [1,8,2]

theorem lf_program (n m B : ℕ) : (program n m B).LoopFree :=
  ⟨lf_rdL ..,lf_rep _ (P := mvL 4 0 (tableBits n) ⨾ frmN 8 4 (tableBits n)) ⟨lf_mvL ..,lf_frmN ..⟩ _,lf_frmL ..⟩

theorem cf_program (n m B : ℕ) : (program n m B).CoinFree := by
  have a := cf_rdL (0 : Fin 42) 12 (B+1) [1,2]
  have b := cf_mvL (4 : Fin 42) 0 (tableBits n)
  have c := cf_frmN (8 : Fin 42) 4 (tableBits n)
  have d : (mvL (4 : Fin 42) 0 (tableBits n) ⨾ frmN 8 4 (tableBits n)).CoinFree := by
    simp only [Prog.CoinFree] at *; simp [Prog.coinFreeB,b,c]
  have h := cf_rep 8 d m
  have f := cf_frmL (41 : Fin 42) B [1,8,2]
  simp only [Prog.CoinFree] at *
  simp [program,rows,Prog.coinFreeB,a,h,f]

noncomputable def machine (n m B : ℕ) := pM (program n m B) (5*B+2)

theorem run_machine (n B : ℕ) (c bank : List Bool) (ts : List (List Bool))
    (ht : ∀ t ∈ ts, t.length = tableBits n) (hc : c.length ≤ B) (hb : bank.length ≤ B)
    (he : (encodeTuple ts).length ≤ B) :
    (machine n ts.length B).run (encodeTuple [c,bank] ++ ts.flatten) =
      PMF.pure (encodeTuple [c,encodeTuple ts,bank]) := by
  let x := encodeTuple [c,bank] ++ ts.flatten
  let s := inputStore (0 : Fin 42) x
  let u := Function.update (updApp s [1,2] [c,bank]) (0 : Fin 42) ts.flatten
  have hflat : ts.flatten.length ≤ (encodeTuple ts).length := by
    clear ht he
    induction ts with
    | nil => simp
    | cons t ts ih => simp only [List.flatten_cons,List.length_append,Prog.encodeTuple_cons,MultiTapeTM.length_frame];omega
  have hx : x.length ≤ 5*B+2 := by simp only [x,List.length_append,PRFMAC.length_two];omega
  have hr : run (rdL 0 12 (B+1) [1,2]) s = u := by
    apply run_rdL (by decide) _ _ _ ts.flatten s rfl (by decide) (by decide)
    · intro a h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> omega
    · simp [s,inputStore,x]
    · simp [s,inputStore]
  have hg := run_rows n ts u ht (by simp [u]) (by simp [u,s,updApp,inputStore])
  rw [machine,run_pM _ (lf_program ..) (cf_program ..) _ _ hx]
  change PMF.pure (run (program n ts.length B) s 41) = _
  rw [program,run_seq,hr,run_seq,hg,run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro a h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [u,s,updApp,inputStore,hc,hb,he])]
  simp [u,s,updApp,inputStore]

theorem cost_machine (n m B : ℕ) : (machine n m B).cost ≤
    KM*(5*B+2+(2*(8*(B+1)+2)+1+(m*((2*tableBits n+1)+(5*tableBits n+2))+1)+(3*(5*B+2)+1))+1)^2 := by
  apply (cost_pM_le _ (lf_program ..) _).trans
  apply le_of_eq
  simp only [program,rows,pcount,pcount_rep,pcount_mvL,pcount_frmN,pcount_rdL,pcount_frmL,List.length_cons,List.length_nil]
  ring

end Foundations.Yao.GroupTables
