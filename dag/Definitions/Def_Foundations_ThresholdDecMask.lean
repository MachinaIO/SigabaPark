import Definitions.Def_Foundations_ThresholdSubsetTape
import Definitions.Def_Foundations_ThresholdDecServerView

/-! # Compiling the hybrid's per-server share replacement -/
namespace Foundations.ThresholdDecMask
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM EtMR
open GenericThresholdSig (Word)
open GenericThresholdSig.IndexScan (tok enc indices)
open GenericThresholdDecC.Hybrid (fill component)

def env (s : Store 42) (w shares acc : Word) :=
  Function.update (Function.update (Function.update s 20 w) 2 shares) 41 acc

def row (k r i : ℕ) : Prog 42 :=
  rdN 3 2 39 (k+1) ⨾ .prim (.copy 22 20) ⨾ mvL 23 22 (tok i).length ⨾ putW 24 (tok i) ⨾
    .prim (.eq 23 24 25) ⨾ .ifBit 25 (.prim (.copy 20 22)) (if i≤r then putW 3 (fill k) else Prog.nop 3) ⨾
    frmN 41 3 k ⨾ clrs [22,23,24,25]

def code (k r : ℕ) : List ℕ → Prog 42
  | [] => Prog.nop 0
  | i::is => row k r i ⨾ code k r is

theorem row_run (s : Store 42) (clean : ∀ i ∈ ([3,22,23,24,25,39] : List (Fin 42)),s i=[])
    (k r i : ℕ) (w x rest acc : Word) (hx : x.length≤k) :
    let hit := w.take (tok i).length=tok i
    run (row k r i) (env s w (frame x++rest) acc) =
      env s (if hit then w.drop (tok i).length else w) rest (acc++frame (if i≤r ∧ ¬hit then fill k else x)) := by
  have a := clean 3 (by decide);have b := clean 22 (by decide);have c := clean 23 (by decide)
  have d := clean 24 (by decide);have e := clean 25 (by decide);have f := clean 39 (by decide)
  dsimp only
  simp only [row,run_seq]
  rw [run_rdN (o:=3) (x:=2) (d:=39) (by decide) (by decide) (by decide) x rest _ _
    (by simp [env]) (by simp [env,f]) (by omega),run_prim,run_mvL (by decide),run_putW,run_prim,run_ifBit]
  by_cases h : w.take (tok i).length=tok i <;> by_cases le : i≤r <;>
    simp [env,Prim.apply,hd,h,le,a,c,run_prim,run_putW,run_nop] <;>
    rw [run_frmN (by decide : (41:Fin 42)≠3) _ _ (by simp [env,Prim.apply,h,le,a,c,fill,hx])] <;>
    funext z <;> rw [run_clrs] <;>
    by_cases zz : z∈([22,23,24,25] : List (Fin 42)) <;>
    simp only [zz,if_true,if_false] <;>
    first
    | (rcases zz with rfl|rfl|rfl|rfl <;> simp_all)
    | (by_cases z=20 <;> by_cases z=2 <;> by_cases z=41 <;> by_cases z=3 <;> simp_all [Function.update_apply])

  all_goals rcases zz with h|h|h|h <;> subst z <;> assumption

theorem code_run (s : Store 42) (clean : ∀ i ∈ ([3,22,23,24,25,39] : List (Fin 42)),s i=[])
    (k r : ℕ) (L : Finset ℕ) (xs : ℕ → Word) (is js : List ℕ) (sub : js.Sublist is)
    (nd : is.Nodup) (mem : ∀ i ∈ is,i∈js ↔ i∈L) (hw : ∀ i ∈ is,(xs i).length≤k) (acc : Word) :
    run (code k r is) (env s (enc js) (encodeTuple (is.map xs)) acc) =
      env s [] [] (acc++encodeTuple (is.map (fun i => component k r L i (xs i)))) := by
  induction sub generalizing acc with
  | slnil => simp [code,run_nop,enc,encodeTuple_nil]
  | @cons js is i sub ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp nd
    have miss : i∉L := fun h => notin (sub.subset ((mem i (by simp)).mpr h))
    have h : (enc js).take (tok i).length ≠ tok i := by
      intro hh
      cases js with
      | nil => simpa [enc,encodeTuple_nil,tok] using hh
      | cons z zs =>
        change ((tok z++enc zs).take (tok i).length)=tok i at hh
        exact notin (GenericThresholdSig.IndexScan.tok_prefix _ hh ▸ sub.subset (List.mem_cons_self ..))
    simp only [code,List.map_cons,encodeTuple_cons,run_seq]
    rw [row_run s clean _ _ _ _ _ _ _ (hw i (by simp))]
    simp only [h,ite_false,not_false_eq_true,and_true]
    rw [ih nd (fun z hz => mem z (by simp [hz])) (fun z hz => hw z (by simp [hz]))]
    simp [component,miss,List.append_assoc]
  | @cons_cons js is i sub ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp nd
    have hit := (mem i (by simp)).mp (by simp)
    have he : enc (i::js)=tok i++enc js := by simp [enc,tok,encodeTuple_cons]
    simp only [code,List.map_cons,encodeTuple_cons,he,run_seq]
    rw [row_run s clean _ _ _ _ _ _ _ (hw i (by simp))]
    simp only [List.take_left',List.drop_left',ite_true,not_true_eq_false,and_false,ite_false]
    rw [ih nd (fun z hz => by have ne : z≠i := fun e => notin (e ▸ hz);simpa [ne] using mem z (by simp [hz]))
      (fun z hz => hw z (by simp [hz]))]
    simp [component,hit,List.append_assoc]

theorem shape (k r : ℕ) (is : List ℕ) : (code k r is).LoopFree ∧ (code k r is).CoinFree := by
  have a := cf_rdN (3:Fin 42) 2 39 (k+1)
  have b := cf_frmN (41:Fin 42) 3 k
  have c := cf_clrs [22,23,24,25]
  have d := coinFree_putW (3:Fin 42) (fill k)
  induction is with
  | nil => exact ⟨trivial,rfl⟩
  | cons i is ih =>
    have e := coinFree_putW (24:Fin 42) (tok i)
    have f := cf_mvL (23:Fin 42) 22 (tok i).length
    constructor
    · by_cases i≤r <;> simp [code,row,LoopFree,Prog.nop,lf_rdN,lf_frmN,lf_clrs,loopFree_putW,lf_mvL,ih.1, *]
    · have g := ih.2
      simp only [CoinFree] at *
      by_cases i≤r <;> simp [code,row,coinFreeB,Prog.nop, *]

theorem count (k r n : ℕ) (is : List ℕ) (h : ∀ i ∈ is,i≤n) :
    (code k r is).pcount ≤ is.length*(40*(n+k+1))+1 := by
  induction is with
  | nil => simp [code,Prog.nop,pcount]
  | cons i is ih =>
    have a := h i (by simp)
    have b := ih (fun z hz => h z (by simp [hz]))
    by_cases i≤r <;> simp [code,row,pcount,Prog.nop,pcount_rdN,pcount_frmN,pcount_clrs,pcount_mvL,
      pcount_putW,tok,unary,fill,MultiTapeTM.length_frame,Nat.add_mul, *] <;> omega

end Foundations.ThresholdDecMask
