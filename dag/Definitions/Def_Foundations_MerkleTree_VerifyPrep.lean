import Definitions.Def_Foundations_MerkleTree_VerifyShape
import Definitions.Def_Foundations_Merkle_WrapperP

/-! # Preparing one verifier climb and carrying its claimed root -/
namespace Foundations.MerkleTree.MTV
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MTP MTP.Pattern MTQ MTS MTL GlueP GGMHM ElGamalM

def bound (q : Params) (pw : List Bool) (T : ℕ) := 100*(lim q pw T +2*(q.depth+1)+10)
def job (l x : List Bool) (ss : List (List Bool)) (ops : List Bool) :=
  encodeTuple [l,l,encodeTuple (x::ss),[],ops,[]]
def vAsm (n : ℕ) (ops : List Bool) : Prog 42 :=
  frmN 7 4 n ⨾ mvL 7 6 n ⨾ .prim (.copy 3 2) ⨾ putW 8 ops ⨾
  frmL 12 n [2,3,7,10,8,11] ⨾ putW 9 [true] ⨾ mvL 9 5 n ⨾ frmL 41 n [12,9]

theorem lf_vAsm (n : ℕ) (o : List Bool) : (vAsm n o).LoopFree :=
  ⟨lf_frmN ..,lf_mvL ..,trivial,loopFree_putW ..,lf_frmL ..,loopFree_putW ..,lf_mvL ..,lf_frmL ..⟩

theorem cf_vAsm (n : ℕ) (o : List Bool) : (vAsm n o).CoinFree := by
  have a := cf_frmN (7 : Fin 42) 4 n; have b := cf_mvL (7 : Fin 42) 6 n
  have c := coinFree_putW (8 : Fin 42) o; have d := cf_frmL 12 n [2,3,7,10,8,11]
  have e := coinFree_putW (9 : Fin 42) [true]; have f := cf_mvL (9 : Fin 42) 5 n
  have g := cf_frmL 41 n [12,9]
  simp only [Prog.CoinFree] at *; simp [vAsm,Prog.coinFreeB, *]

def branch (q : Params) (pw : List Bool) (T : ℕ) (a : ℕ × ℕ) :=
  parseP fields (vAsm (bound q pw T) (opsW (opsC a.2 q.depth))) (bound q pw T)

theorem cf_branch (q : Params) (pw : List Bool) (T : ℕ) (a : ℕ × ℕ) : (branch q pw T a).CoinFree := by
  have h := cf_rdL (0 : Fin 42) 39 (bound q pw T) fields
  have h' := cf_vAsm (bound q pw T) (opsW (opsC a.2 q.depth))
  simp only [Prog.CoinFree] at *; simp [branch,parseP,Prog.coinFreeB, *]

theorem job_len (q : Params) (pw l x y : List Bool) (j T : ℕ) (ss : List (List Bool))
    (h : (wire pw l j x y ss).length ≤ lim q pw T) :
    (job l x ss (opsW (opsC j q.depth))).length ≤ bound q pw T := by
  simp only [job,wire,encodeTuple_cons,encodeTuple_nil,List.length_append,Prog.length_frame,
    List.length_nil,length_opsW,opsC,List.length_cons,length_opsS,bound] at *; omega

theorem branch_law (q : Params) (pw l x y : List Bool) (m j T : ℕ) (ss : List (List Bool))
    (h : (wire pw l j x y ss).length ≤ lim q pw T) :
    run (branch q pw T (m,j)) (inputStore 0 (wire pw l j x y ss)) 41 =
    encodeTuple [job l x ss (opsW (opsC j q.depth)),true::y] := by
  let n := bound q pw T
  let ops := opsW (opsC j q.depth)
  let ws := [pw,l,unary (j+1),x,y,encodeTuple ss]
  have hw (w) (hm : w ∈ ws) : w.length < n := by
    have e := word_le_tuple hm
    change (encodeTuple ws).length ≤ lim q pw T at h
    dsimp [n,bound]; omega
  have hc := cf_branch q pw T (m,j)
  have hp := run_parseM fields (by unfold fields Reserved; decide) _ (lf_vAsm n ops) (cf_vAsm ..)
    n (lim q pw T) ws rfl hw h
  change (parseP fields (vAsm n ops) n).CoinFree at hc
  have hraw : (encodeTuple ws).length ≤ lim q pw T := h
  rw [parseM,run_pM _ (lf_parseP fields (lf_vAsm ..) _) hc _ _ hraw] at hp
  have hinj {a b : List Bool} (e : PMF.pure a = PMF.pure b) : a=b := by
    have : a ∈ (PMF.pure b).support := e ▸ (PMF.mem_support_pure_iff a a).mpr rfl
    simpa using this
  change run (parseP fields (vAsm n ops) n) (inputStore 0 (encodeTuple ws)) 41 = _
  rw [hinj hp]
  have hj := job_len q pw l x y j T ss h
  change (job l x ss ops).length ≤ n at hj
  have hx := hw x (by simp [ws]); have hy := hw y (by simp [ws])
  have hss := hw (encodeTuple ss) (by simp [ws]); have hl := hw l (by simp [ws])
  have hq : (MultiTapeTM.frame x ++ encodeTuple ss).length ≤ n := by
    simpa [encodeTuple_cons] using (word_le_tuple (w := encodeTuple (x::ss))
      (ws := [l,l,encodeTuple (x::ss),[],ops,[]]) (by simp)).trans hj
  have hq' := hq
  simp only [List.length_append,Prog.length_frame] at hq'
  have ho := (word_le_tuple (w := ops) (ws := [l,l,encodeTuple (x::ss),[],ops,[]]) (by simp)).trans hj
  change run (vAsm n ops) (ld fields ws) 41 = _
  rw [vAsm,run_seq,run_frmN (by decide) n _ (show (ld fields ws 4).length ≤ n from hx.le),run_seq,run_mvL (by decide),
    run_seq,run_prim,run_seq,run_putW]
  rw [run_seq,run_frmL_full 12 n [2,3,7,10,8,11] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Prim.apply,ld,fields,ws,updApp,Function.update_apply,List.take_of_length_le hss.le,hl.le,hq',ho])]
  rw [run_seq,run_putW,run_seq,run_mvL (by decide)]
  have hh : (encodeTuple [l,l,MultiTapeTM.frame x ++ encodeTuple ss,[],ops,[]]).length ≤ n := hj
  rw [run_frmL 41 n [12,9] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [clrL,Prim.apply,ld,fields,ws,updApp,Function.update_apply,List.take_of_length_le hss.le,
        List.take_of_length_le hy.le,hh] <;> omega)]
  simp [clrL,Prim.apply,ld,fields,ws,updApp,Function.update_apply,List.take_of_length_le hss.le,
    List.take_of_length_le hy.le,job,encodeTuple_cons,ops]

def reject : Prog 42 := putW 41 (encodeTuple [[],[]])
noncomputable def prep (q : Params) (pw : List Bool) (T : ℕ) : Machine :=
  boundedM (route q pw (branch q pw T) reject (pairs q T)) (lim q pw T)

theorem det_prep (q : Params) (pw : List Bool) (T : ℕ) : (prep q pw T).Deterministic :=
  deterministic_boundedM _ (cf_route _ _ _ _ _ (cf_branch q pw T) (coinFree_putW ..)) _

theorem prep_law (q : Params) (pw w : List Bool) (T : ℕ) :
    (prep q pw T).run w =
    PMF.pure (run (((locate q pw (w.take (lim q pw T+1)) (pairs q T)).map (branch q pw T)).getD reject)
      (inputStore 0 (w.take (lim q pw T+1))) 41) := by
  have hl : (route q pw (branch q pw T) reject (pairs q T)).LoopFree := lf_route _ _ _ _ _ (fun a => lf_parseP _ (lf_vAsm ..) _) (loopFree_putW ..)
  have hc : (route q pw (branch q pw T) reject (pairs q T)).CoinFree := cf_route _ _ _ _ _ (cf_branch q pw T) (coinFree_putW ..)
  rw [prep,run_boundedM _ hl hc,run_route]
end Foundations.MerkleTree.MTV
