import Definitions.Def_Foundations_GeneralLamportRedTable
import Definitions.Def_Foundations_GeneralLamportNativeExtract
import Definitions.Def_Foundations_GeneralLamportNativePosition

/-! Extract a single chosen coordinate from the compact signature. For every
preceding set bit the tape program consumes exactly one framed preimage. A
missing coordinate produces the empty word. -/
namespace Foundations.GeneralLamport.Native.RedExtract
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ElGamalM GlueP GGMHM
open ShamirRoot
abbrev W := List Bool

def advance (w : ℕ) : Prog 42 := .ifBit 1 (dropL 2 (2*w+1)) (nop 41) ⨾ .prim (.tail 1)
def take (w : ℕ) : Prog 42 := .ifBit 1 (rdN 41 2 39 (w+1)) (nop 41)
def prog (w j : ℕ) : Prog 42 := rep 41 (advance w) j ⨾ take w

theorem flags (w j : ℕ) : (prog w j).LoopFree ∧ (prog w j).CoinFree := by
  have lf : (advance w).LoopFree := ⟨⟨lf_dropL ..,trivial⟩,trivial⟩
  have cf : (advance w).CoinFree :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨cf_dropL ..,rfl⟩,rfl⟩
  exact ⟨⟨lf_rep _ lf _,lf_rdN ..,trivial⟩,Bool.and_eq_true_iff.mpr
    ⟨cf_rep _ cf _,Bool.and_eq_true_iff.mpr ⟨cf_rdN ..,rfl⟩⟩⟩

def consume (bs : W) (j : ℕ) := ((bs.take j).filter id).length

theorem advance_run (w j : ℕ) (bs : W) (ss : List W) (s : Store 42)
    (hm : s 1=bs) (hs : s 2=encodeTuple ss) (hw : ∀ x∈ss,x.length=w)
    (hl : ss.length=(bs.filter id).length) :
    run (rep 41 (advance w) j) s=Function.update
      (Function.update s 2 (encodeTuple (ss.drop (consume bs j)))) 1 (bs.drop j) := by
  induction j generalizing s ss bs with
  | zero => simp [rep,run_nop,consume,← hs,← hm,Function.update_eq_self]
  | succ j ih =>
    cases bs with
    | nil =>
      have se : ss=[] := List.length_eq_zero_iff.mp (by simpa using hl)
      subst ss
      have one : run (advance w) s=s := by
        simp [advance,run_ifBit,hm,run_nop,run_prim,Prim.apply]
      rw [rep,run_seq,one,ih [] [] s hm hs (by simp) (by simp)]
      simp [consume]
    | cons b bs =>
      cases b with
      | false =>
        have one : run (advance w) s=Function.update s 1 bs := by
          simp [advance,run_ifBit,hm,run_nop,run_prim,Prim.apply]
        rw [rep,run_seq,one,ih bs ss _ (by simp) (by simpa using hs) hw (by simpa using hl)]
        funext i
        by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> simp [h1,h2,consume,Function.update_apply]
      | true =>
        obtain _|⟨x,xs⟩ := ss
        · simp at hl
        have hx := hw x (.head ..)
        have hd : (s 2).drop (2*w+1)=encodeTuple xs := by
          rw [hs,encodeTuple_cons];exact List.drop_left' (by rw [length_frame,hx])
        have one : run (advance w) s=Function.update (Function.update s 2 (encodeTuple xs)) 1 bs := by
          simp [advance,run_ifBit,hm,run_dropL,hd,run_prim,Prim.apply]
        rw [rep,run_seq,one,ih bs xs _ (by simp) (by simp) (fun z hz => hw z (.tail _ hz)) (by simpa using hl)]
        funext i
        by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> simp [h1,h2,consume,Function.update_apply]

theorem num {n : ℕ} (S : Finset (Fin n)) (zs : List (Fin n)) :
    ((zs.map fun z => decide (z∈S)).filter id).length=(zs.filter fun z => decide (z∈S)).length := by
  induction zs with
  | nil => rfl
  | cons z zs ih => by_cases h : z∈S <;> simp [h,ih]

theorem ranked {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (h : i∈S) :
    consume (mask S) i.val = (ordered S).idxOf i := by
  let pre := (List.finRange n).take i.val
  let tail := (List.finRange n).drop (i.val+1)
  have hi : i.val<(List.finRange n).length := by simpa using i.isLt
  have split : List.finRange n=pre++i::tail := by
    rw [← List.take_append_drop i.val (List.finRange n),List.drop_eq_getElem_cons hi];simp [pre,tail]
  have notin : i∉pre := by
    intro hm
    obtain ⟨j,hj,e⟩ := List.getElem_of_mem hm
    have he : j=i.val := by simpa [pre] using congrArg Fin.val e
    have hlt : j < i.val := by simpa [pre,Nat.min_eq_left i.isLt.le] using hj
    omega
  have eq : mask S=(List.finRange n).map (fun z => decide (z∈S)) := by simp [mask,List.ofFn_eq_map]
  rw [eq,consume,← List.map_take,ordered,split,List.filter_append,List.idxOf_append]
  have no : ¬i∈pre.filter (fun z => decide (z∈S)) := fun m => notin (List.mem_filter.mp m).1
  have takeEq : (pre++i::tail).take i.val=pre := by
    have len : pre.length=i.val := by simp [pre,Nat.min_eq_left i.isLt.le]
    nth_rw 1 [← len];exact List.take_left
  rw [takeEq,num];simp [no,h]

noncomputable def stage (a : Config) (j : Position.Idx a) : Stage :=
  ⟨parseM [1,2] (prog a.p.outLen j.val) (RedHandler.L a+1) (RedHandler.L a),_,
    cost_parseM_le _ (flags _ _).1 _ _⟩

theorem stage_run (a : Config) (j : Position.Idx a) (S : Finset (Position.Idx a)) (hj : j∈S)
    (ss : List W) (hw : ∀ x∈ss,x.length=a.p.outLen) (hl : ss.length=(ordered S).length)
    (cap : (encodeTuple [mask S,encodeTuple ss]).length≤RedHandler.L a) :
    (stage a j).M.run (encodeTuple [mask S,encodeTuple ss]) =
      PMF.pure (extractWord S j (encodeTuple ss)) := by
  let s : Store 42 := ld [1,2] [mask S,encodeTuple ss]
  let k := (ordered S).idxOf j
  have hi : k < ss.length := by rw [hl];exact List.idxOf_lt_length_iff.mpr (by simp [ordered,hj])
  have hn : j.val < (mask S).length := by simpa [mask] using j.isLt
  have hh : (mask S)[j.val]=true := by simp [mask,hj]
  have hs : ss.length=((mask S).filter id).length := by
    simpa [mask,ordered,List.ofFn_eq_map,num] using hl
  rw [stage,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (fun z hz => Nat.lt_succ_of_le ((Cascade.PacketRoute.field_len _ _ hz).trans cap)) cap]
  change PMF.pure (run (prog a.p.outLen j.val) s 41)=_
  rw [prog,run_seq,advance_run _ _ _ _ _ (show s 1=mask S by simp [s,ld,updApp])
    (show s 2=encodeTuple ss by simp [s,ld,updApp]) hw hs,ranked _ _ hj,take,run_ifBit]
  simp only [Function.update_self,List.drop_eq_getElem_cons hn,hh,hd_cons,ite_true]
  let store := Function.update (Function.update s 2 (encodeTuple (ss.drop k))) 1 (true::(mask S).drop (j.val+1))
  have rd := run_rdN (o:=41) (x:=2) (d:=39) (by decide) (by decide) (by decide)
    ss[k] (encodeTuple (ss.drop (k+1))) (a.p.outLen+1) store (by
      change encodeTuple (ss.drop k)=_
      rw [List.drop_eq_getElem_cons hi,encodeTuple_cons])
    (by simp [store,s,ld,updApp]) (by rw [hw _ (List.getElem_mem ..)];omega)
  change PMF.pure (run (rdN 41 2 39 (a.p.outLen+1)) store 41)=_
  rw [rd];simp [store,s,ld,updApp,extractWord,Glue.decL_encodeTuple,List.getElem?_eq_getElem (show (ordered S).idxOf j < ss.length from hi),k]
end Foundations.GeneralLamport.Native.RedExtract
