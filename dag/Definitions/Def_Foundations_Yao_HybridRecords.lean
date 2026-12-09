import Definitions.Def_Foundations_Yao_HybridSeedRead
import Definitions.Def_Foundations_Yao_ClearWires

/-! Assemble fixed-stride records for the dynamic gate reader. Each record
carries both keys, its entire ideal-word block, the clear and permutation bits,
and the public comparisons with the current hybrid wire. -/
namespace Foundations.Yao.HybridRecords
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM Garbling GlueP ElGamalM

structure Wire where
  perm : Bool
  clear : Bool
  keys : List Bool
  ideal : List Bool

def flags (j w : ℕ) := [decide (w=j),decide (w<j)]
def record (j w : ℕ) (r : Wire) := flags j w ++ [r.perm] ++ frame [r.clear] ++ r.keys ++ r.ideal
def width (K I : ℕ) := 6+K+I

def one (K I j w : ℕ) : Prog 42 := NumberKit.emitW 6 (flags j w) ⨾
  mvL 6 2 1 ⨾ mvL 6 3 3 ⨾ mvL 6 4 K ⨾ mvL 6 5 I ⨾ frmN 8 6 (width K I)
def program (K I j : ℕ) : ℕ → ℕ → Prog 42
  | _,0 => nop 8
  | w,m+1 => one K I j w ⨾ program K I j (w+1) m

def streams (rs : List Wire) (out : List Bool) (s : Store 42) : Store 42 :=
  Function.update (Function.update (Function.update (Function.update (Function.update s
    2 (rs.map Wire.perm)) 3 (ClearWires.bank (rs.map Wire.clear))) 4 (rs.flatMap Wire.keys))
    5 (rs.flatMap Wire.ideal)) 8 out

def pack (j : ℕ) : ℕ → List Wire → List (List Bool)
  | _,[] => []
  | w,r::rs => record j w r :: pack j (w+1) rs

theorem length_record {K I : ℕ} (j w : ℕ) (r : Wire) (hk : r.keys.length = K) (hi : r.ideal.length = I) :
    (record j w r).length = width K I := by simp [width,record,flags,Turing.MultiTapeTM.length_frame,hk,hi];omega

theorem run_one (K I j w : ℕ) (r : Wire) (rs : List Wire) (s : Store 42) (acc : List Bool)
    (hk : r.keys.length = K) (hi : r.ideal.length = I) (h6 : s 6 = []) :
    run (one K I j w) (streams (r::rs) acc s) = streams rs (acc++frame (record j w r)) s := by
  let S := streams (r::rs) acc s
  let T := Function.update S (6 : Fin 42) (flags j w)
  let U := Function.update (Function.update T (6 : Fin 42) (flags j w++[r.perm])) 2 (rs.map Wire.perm)
  let V := Function.update (Function.update U (6 : Fin 42) (flags j w++[r.perm]++frame [r.clear])) 3
    (ClearWires.bank (rs.map Wire.clear))
  let W := Function.update (Function.update V (6 : Fin 42) (flags j w++[r.perm]++frame [r.clear]++r.keys)) 4
    (rs.flatMap Wire.keys)
  let X := Function.update (Function.update W (6 : Fin 42) (record j w r)) 5 (rs.flatMap Wire.ideal)
  have h0 : run (NumberKit.emitW 6 (flags j w)) S = T := by simp [NumberKit.run_emitW,S,T,streams,h6]
  have h1 : run (mvL 6 2 1) T = U := by simp [run_mvL (by decide : (6 : Fin 42) ≠ 2),U,T,S,streams]
  have h2 : run (mvL 6 3 3) U = V := by
    rw [run_mvL (by decide)]
    have hf : (frame [r.clear]).length = 3 := by simp [Turing.MultiTapeTM.length_frame]
    simp [V,U,T,S,streams,ClearWires.bank,Prog.encodeTuple_cons,← hf]
  have h3 : run (mvL 6 4 K) V = W := by
    simp [run_mvL (by decide : (6 : Fin 42) ≠ 4),W,V,U,T,S,streams,← hk]
  have h4 : run (mvL 6 5 I) W = X := by
    simp [run_mvL (by decide : (6 : Fin 42) ≠ 5),X,W,V,U,T,S,streams,record,← hi]
  change run (one K I j w) S = _
  rw [one,run_seq,h0,run_seq,h1,run_seq,h2,run_seq,h3,run_seq,h4,run_frmN (by decide) _ _
    (by simpa [X] using (length_record j w r hk hi).le)]
  funext i
  by_cases h : i ∈ ([2,3,4,5,6,8] : List (Fin 42))
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [X,W,V,U,T,S,streams,h6]
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    obtain ⟨a,b,c,d,e,f⟩ := h
    simp [X,W,V,U,T,S,streams,a,b,c,d,e,f]

theorem run_program (K I j w : ℕ) (rs : List Wire) (s : Store 42) (acc : List Bool)
    (hs : ∀ r ∈ rs, r.keys.length = K ∧ r.ideal.length = I) (h6 : s 6 = []) :
    run (program K I j w rs.length) (streams rs acc s) = streams [] (acc++encodeTuple (pack j w rs)) s := by
  induction rs generalizing w acc with
  | nil => simp [program,pack,Prog.encodeTuple_nil]
  | cons r rs ih =>
    have h := hs r (by simp)
    rw [List.length_cons,program,run_seq,run_one _ _ _ _ _ _ _ _ h.1 h.2 h6,ih (w+1) _
      (fun t ht => hs _ (by simp [ht]))]
    simp [pack,Prog.encodeTuple_cons,List.append_assoc]

theorem certified (K I j w m : ℕ) : (program K I j w m).LoopFree ∧ (program K I j w m).CoinFree ∧
    pcount (program K I j w m) = m*(3+3+7+(2*K+1)+(2*I+1)+(5*width K I+2))+1 := by
  have hl (w : ℕ) : (one K I j w).LoopFree := ⟨DHM.lf_emitW ..,lf_mvL ..,lf_mvL ..,lf_mvL ..,lf_mvL ..,lf_frmN ..⟩
  have hc (w : ℕ) : (one K I j w).CoinFree := by
    have e := NumberKit.coinFree_emitW (6 : Fin 42) (flags j w)
    have a := cf_mvL (6 : Fin 42) 2 1
    have b := cf_mvL (6 : Fin 42) 3 3
    have c := cf_mvL (6 : Fin 42) 4 K
    have d := cf_mvL (6 : Fin 42) 5 I
    have f := cf_frmN (8 : Fin 42) 6 (width K I)
    simp_all [one,Prog.CoinFree,coinFreeB]
  induction m generalizing w with
  | zero => exact ⟨trivial,rfl,by simp [program,pcount,Prog.nop]⟩
  | succ m ih =>
    have h := ih (w+1)
    exact ⟨⟨hl w,h.1⟩,Bool.and_eq_true_iff.mpr ⟨hc w,h.2.1⟩,by
      simp only [program,pcount,one,DHM.pcount_emitW,flags,List.length_cons,List.length_nil,
        pcount_mvL,pcount_frmN,h.2.2];ring⟩

end Foundations.Yao.HybridRecords
