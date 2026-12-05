import Definitions.Def_Foundations_ThresholdRuntimePath

/-! Read actual child indices, accumulate their framed prefix, and compare
it on tape against the requested gate. A match dispatches the scalar lookup.
The input cursor and the emitted matrix prefix survive every transition. -/
set_option maxHeartbeats 1500000
namespace Foundations.ThresholdRuntimeScan
open SigabaNeo SigabaNeo.Tape Prog Cslib Turing GlueP GGMHM ElGamalM SigabaNeo.Lattices.Algo
open ThresholdFormulaLookup ThresholdRuntimePath ThresholdFormulaImageTape

def store (input addr ex pref acc out : Word) : Store 42 := fun j =>
  if j=0 then input else if j=4 then acc else if j=5 then addr else if j=6 then ex
  else if j=7 then pref else if j=41 then out else []

def loadPower (w q A E : ℕ) : Prog 42 :=
  .prim (.copy 3 6) ⨾ .prim (.copy 10 8) ⨾ frmN 3 10 A ⨾ scan (toBits w 0) (scalar w q E (List.range A))

def slot (w q A E : ℕ) : Prog 42 :=
  rdN 8 0 2 (A+1) ⨾ .prim (.eq 7 5 9) ⨾ .ifBit 9 (loadPower w q A E) (nop 4) ⨾
    frmN 7 8 A ⨾ .prim (.clear 3) ⨾ .prim (.clear 9)

theorem loaded (w q A E i e : ℕ) (hi : i<A) (he : e∈(List.range E).map (·+1))
    (s : Store 42) (h8 : s 8=digit i) (h6 : s 6=MultiTapeTM.frame (digit e)) (h1 : s 1=[]) (h2 : s 2=[]) :
    run (loadPower w q A E) s =
      Function.update (Function.update (Function.update s 3 (token [i] e)) 10 []) 4 (powerWord w q i e) := by
  simp only [loadPower,run_seq,run_prim,Prim.apply]
  rw [run_frmN (by decide) _ _ (by simp [h8,digit];omega),run_scan _ _ _ (by simpa using h1) (by simpa using h2)]
  have eq : MultiTapeTM.frame (digit e)++MultiTapeTM.frame (digit i)=token [i] e := by
    simp [token,digit,encodeTuple_cons,encodeTuple_nil]
  simp [h6,h8,eq,scalar_law _ _ _ _ _ he,List.mem_range.mpr hi,Function.update_comm (show (3:Fin 42)≠10 by decide)]

theorem one (w q A E i e : ℕ) (hi : i<A) (he : e∈(List.range E).map (·+1))
    (p y : List ℕ) (tail a o : Word) :
    run (slot w q A E)
      (store (MultiTapeTM.frame (digit i)++tail) (path y) (MultiTapeTM.frame (digit e)) (path p) a o)=
      store tail (path y) (MultiTapeTM.frame (digit e)) (path (p++[i]))
        (if p=y then powerWord w q i e else a) o := by
  let s := store (MultiTapeTM.frame (digit i)++tail) (path y) (MultiTapeTM.frame (digit e)) (path p) a o
  change run (slot w q A E) s=_
  simp only [slot,run_seq,run_prim,Prim.apply]
  rw [run_rdN (by decide) (by decide) (by decide) (digit i) tail _ _ (by rfl) (by rfl) (by simp [digit];omega)]
  simp only [run_ifBit]
  by_cases h : p=y
  · subst y
    rw [if_pos (by simp [s,store,hd]),loaded _ _ _ _ _ _ hi he (h1:=by simp [s,store])
      (h2:=by simp [s,store]) (h6:=by simp [s,store]) (h8:=by simp [s,store]),
      run_frmN (by decide) _ _ (by simp [s,store,digit];omega)]
    funext j
    fin_cases j <;> simp [s,store,path_append]
  · rw [if_neg (by simp [s,store,hd,path_inj,h]),run_nop,
      run_frmN (by decide) _ _ (by simp [s,store,digit];omega)]
    funext j
    fin_cases j <;> simp [s,store,path_append,h]

def slots (w q A E : ℕ) : ℕ → Prog 42
  | 0 => nop 4
  | d+1 => slot w q A E ⨾ slots w q A E d

theorem many (w q A E e : ℕ) (he : e∈(List.range E).map (·+1)) (is : List ℕ)
    (hi : ∀ i∈is,i<A) (p y : List ℕ) (tail a o : Word) :
    run (slots w q A E is.length)
      (store (path is++tail) (path y) (MultiTapeTM.frame (digit e)) (path p) a o)=
      store tail (path y) (MultiTapeTM.frame (digit e)) (path (p++is)) (visit w q e y p is a) o := by
  induction is generalizing p a with
  | nil => simp [slots,path,encodeTuple_nil,run_nop,visit]
  | cons i is ih =>
    have hi' := hi i (by simp)
    have eq : path (i::is)=MultiTapeTM.frame (digit i)++path is := by simp [path,encodeTuple_cons]
    rw [List.length_cons,slots,run_seq,eq,List.append_assoc,one w q A E i e hi' he,ih (fun j hj => hi j (by simp [hj]))]
    simp [List.append_assoc,visit]

end Foundations.ThresholdRuntimeScan
