import Definitions.Def_Foundations_ThresholdRSAResponsePort

/-! Exercise 22.9(c). Given the RSA preimage, its ciphertext, and the two
signed exponents of one corrupted server, compute the six unit responses.
Every exponentiation, negative correction and serialization uses a tape
machine. The same stages handle all secret keys and all modulus values of
the prescribed word width. -/
namespace Foundations.ThresholdRSAReplies
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot
open ThresholdRSAUnitTape (word)
variable {n : ℕ} [NeZero n]

def delta (i j b : Fin 3) : ℤ := (if i=b then 1 else 0)-(if j=b then 1 else 0)

theorem correct_delta (i j : Fin 3) (c x : (ZMod n)ˣ) (k : ℤ × ℤ) :
    ThresholdRSAThree.simulate i k c x j =
    (c^k.1*x^(delta i j 1),c^k.2*x^(delta i j 2)) := by
  fin_cases i <;> fin_cases j <;> simp [ThresholdRSAThree.simulate,delta,div_eq_mul_inv]

def scalars (w e : ℕ) := [w,w,1,e,w,1,1]
def adjust := Expr.cat (.framed (.cat (.reg 5) (.reg 1))) (tuple [.reg 6,.reg 5,.reg 1,.reg 0,.reg 7])

noncomputable def scalar (w e : ℕ) :=
  ShamirRoot.seq (save (scalars w e) (ThresholdRSAResponsePort.arg w 0 0) (ThresholdRSAResponsePort.powerStage w e))
    (ShamirRoot.seq (route (w::scalars w e) adjust) (ThresholdRSAResponsePort.powerStage w 1))

def args (w e : ℕ) (c x : (ZMod n)ˣ) (k d : ℤ) :=
  [toBits w n,word w c,[decide (k<0)],toBits e k.natAbs,word w x,[decide (d<0)],toBits 1 d.natAbs]

theorem component (w e : ℕ) (hw : n<2^w) (hn : 1<n) (c x : (ZMod n)ˣ) (k d : ℤ)
    (hk : k.natAbs<2^e) (hd : d.natAbs<2) :
    (scalar w e).M.run (encodeTuple (args w e c x k d))=PMF.pure (word w (c^k*x^d)) := by
  let ws := args w e c x k d
  let z := word w (c^k)
  have hl : ws.map List.length=scalars w e := by simp [ws,args,scalars,word]
  have hl' : (z::ws).map List.length=w::scalars w e := by simp [z,word,hl]
  have h := ThresholdRSAResponsePort.one w e c k hw hn hk
  have ha : eval id (encodeTuple ws) ws (ThresholdRSAResponsePort.arg w 0 0)=
    AccumulatorSignedPower.input w e n 1 (c:ZMod n).val k.natAbs (decide (k<0)) := by
    simp [ws,args,ThresholdRSAResponsePort.arg,word,eval,frame_id,AccumulatorSignedPower.input,AccumulatorSignedPower.rest]
  rw [← ha] at h
  have hs := save_run _ _ _ ws z hl h
  have hr := route_run _ adjust _ hl'
  have hb : eval id (encodeTuple (z::ws)) (z::ws) adjust =
    AccumulatorSignedPower.input w 1 n ((c^k : (ZMod n)ˣ):ZMod n).val (x:ZMod n).val d.natAbs (decide (d<0)) := by
    simp [ws,z,args,adjust,word,eval,frame_id,AccumulatorSignedPower.input,AccumulatorSignedPower.rest]
  rw [hb] at hr
  change (scalar w e).M.run (encodeTuple ws)=_
  rw [scalar,followed _ _ _ _ hs,followed _ _ _ _ hr,ThresholdRSAResponsePort.powerStage,
    followed _ _ _ _ (ThresholdRSAUnitTape.signed w 1 hw hn x (c^k) d hd)]
  exact AccumulatorBinding.unbox_run ..

def inputWidths (w e : ℕ) := [w,w,1,e,1,e,w]
def job (w : ℕ) (i j : Fin 3) (second : Bool) (off : ℕ) :=
  let pos := if second then 4 else 2
  let d := delta i j (if second then 2 else 1)
  tuple [.reg off,.reg (off+1),.reg (off+pos),.reg (off+(pos+1)),.reg (off+6),
    .literal [decide (d<0)],.literal (toBits 1 d.natAbs)]
def wiresIn (w e : ℕ) (c x : (ZMod n)ˣ) (k : ℤ × ℤ) :=
  ThresholdRSAResponsePort.fields w e c k ++ [word w x]

def jobs : List (Fin 3 × Bool) := [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)]

noncomputable def collect (w e : ℕ) (i : Fin 3) (off : ℕ) : List (Fin 3 × Bool) → Stage
  | [] => route (List.replicate off w ++ inputWidths w e) (tuple (((List.range off).reverse).map Expr.reg))
  | (j,b)::rest => ShamirRoot.seq (save (List.replicate off w ++ inputWidths w e) (job w i j b off) (scalar w e))
      (collect w e i (off+1) rest)

def value (w : ℕ) (i : Fin 3) (c x : (ZMod n)ˣ) (k : ℤ × ℤ) (z : Fin 3 × Bool) :=
  let r := ThresholdRSAThree.simulate i k c x z.1
  word w (if z.2 then r.2 else r.1)

theorem collect_run (w e : ℕ) (hw : n<2^w) (hn : 1<n) (i : Fin 3) (c x : (ZMod n)ˣ) (k : ℤ × ℤ)
    (hk : k.1.natAbs<2^e ∧ k.2.natAbs<2^e) (js : List (Fin 3 × Bool)) (acc : List (List Bool))
    (hacc : ∀ v∈acc,v.length=w) :
    (collect w e i acc.length js).M.run (encodeTuple (acc++wiresIn w e c x k)) =
    PMF.pure (encodeTuple (acc.reverse ++ js.map (value w i c x k))) := by
  let base := wiresIn w e c x k
  have hl : (acc++base).map List.length=List.replicate acc.length w ++ inputWidths w e := by
    have h : acc.map List.length=List.replicate acc.length w := by
      simpa using (List.eq_replicate_of_mem (l:=acc.map List.length) (a:=w) (by simpa using hacc))
    simp [base,wiresIn,ThresholdRSAResponsePort.fields,word,inputWidths,h]
  induction js generalizing acc with
  | nil =>
    rw [collect,route_run _ _ _ hl]
    simp only [List.map_nil,List.append_nil,eval_tuple,List.map_map]
    congr 2
    rw [List.map_reverse]
    apply congrArg List.reverse
    apply List.ext_getElem
    · simp
    · intro a ha h'
      simp [eval,Function.comp_def,List.getElem?_append,show a<acc.length by simpa using ha]
  | cons z rest ih =>
    obtain ⟨j,b⟩ := z
    let v := value w i c x k (j,b)
    have hv : v.length=w := length_toBits ..
    have runJob : (scalar w e).M.run (eval id (encodeTuple (acc++base)) (acc++base) (job w i j b acc.length)) =
        PMF.pure v := by
      have dd (l : Fin 3) : (delta i j l).natAbs<2 := by
        unfold delta; split_ifs <;> decide
      cases b <;> simp only [v,value,correct_delta,Bool.false_eq_true,ite_false,ite_true]
      all_goals
        apply Eq.trans _ (component w e hw hn c x _ _ (by first | exact hk.1 | exact hk.2) (dd _))
        apply congrArg (scalar w e).M.run
        simp [job,eval_tuple,eval,args,base,wiresIn,ThresholdRSAResponsePort.fields,word,
          List.getElem?_append, Nat.not_lt_of_ge]
    have hs := save_run _ _ _ _ _ hl runJob
    rw [collect,followed _ _ _ _ hs]
    have hh := ih (v::acc) (by simpa [hv] using hacc) (by change v.length::(acc++base).map List.length = _; rw [hv,hl]; rfl)
    simpa [v,List.append_assoc] using hh

theorem full (w e : ℕ) (hw : n<2^w) (hn : 1<n) (i : Fin 3) (c x : (ZMod n)ˣ) (k : ℤ × ℤ)
    (hk : k.1.natAbs<2^e ∧ k.2.natAbs<2^e) :
    (collect w e i 0 jobs).M.run (encodeTuple (wiresIn w e c x k)) =
      PMF.pure (encodeTuple (jobs.map (value w i c x k))) := by
  simpa using collect_run w e hw hn i c x k hk jobs [] (by simp)

end Foundations.ThresholdRSAReplies
