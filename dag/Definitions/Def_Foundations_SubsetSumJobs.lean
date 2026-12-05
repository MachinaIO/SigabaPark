import Definitions.Def_Foundations_SubsetSumProjection
import Definitions.Def_Foundations_SubsetSumVerifyCost
import Definitions.Def_Foundations_DH_Machines

/-! Each Goldreich–Levin parity query sends a shifted subset-sum instance
to the distinguisher. One tape program translates the running input by all
of the prescribed vectors and frames the jobs in their original order. -/
namespace Foundations.SubsetSumJobs
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing ModArith
open SubsetSumVerifyTape
variable {q : ℕ} [NeZero q]
def words (w : ℕ) (xs : List (ZMod q)) := xs.flatMap (fun x => toBits w x.val)
def translated (w : ℕ) (xs ds : List (ZMod q)) := words w (xs.zipWith (·+·) ds)
def readP (w v : ℕ) : Prog 20 :=
  .prim (.clear 4) ⨾ NumberKit.moveN 4 0 w ⨾ putW 5 (toBits w v)
def shiftP (w : ℕ) : List (ZMod q) → Prog 20
  | [] => .prim (.snoc 1 false)
  | d::ds => readP w d.val ⨾ mmAdd ⨾ NumberKit.frameMoveN 1 4 w ⨾ shiftP w ds
def jobs (w : ℕ) : List (List (ZMod q)) → Prog 20
  | [] => nop 1
  | d::ds => .prim (.copy 0 8) ⨾ shiftP w d ⨾ jobs w ds
def program (w : ℕ) (ds : List (List (ZMod q))) : Prog 20 :=
  putW 3 (toBits w q) ⨾ putW 7 [true] ⨾ jobs w ds
noncomputable def machine (w l : ℕ) (ds : List (List (ZMod q))) := (program w ds).toMachine 8 1 (w*l)

theorem shift_run (w : ℕ) (hw : 2*q ≤ 2^w) (xs ds : List (ZMod q)) (h : xs.length=ds.length)
    (s : Store 20) (h0 : s 0=words w xs) (h3 : s 3=toBits w q) (h7 : s 7=[true]) (hc : Clean s) :
    let v := run (shiftP w ds) s
    v 1=s 1++MultiTapeTM.frame (translated w xs ds) ∧ v 3=s 3 ∧ v 7=s 7 ∧ v 8=s 8 ∧ Clean v := by
  have hm := NeZero.pos q
  have hq : q<2^w := by omega
  have wp : 0<w := by cases w <;> simp_all <;> omega
  induction ds generalizing xs s with
  | nil =>
    cases xs <;> simp_all [shiftP,words,translated,NumberKit.frame_eq,NumberKit.frameBody,run_prim,Prim.apply,Function.update_of_ne]
    exact keep hc (by decide : (1:Fin 20).val<9) _
  | cons d ds ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      let r := run (readP w d.val) s
      have e : r=Function.update (Function.update (Function.update (Function.update s 4 []) 4 (toBits w x.val))
        0 (words w xs)) 5 (toBits w d.val) := by
        simp [r,readP,run_seq,run_prim,Prim.apply,NumberKit.run_moveN (by decide : (4:Fin 20)≠0),run_putW,h0,words]
      have cr : Clean r := by rw [e]; repeat first | apply keep _ (by decide) | exact hc
      have upr : run mmAdd r = Function.update r 4 (toBits w (x+d).val) := by
        have vq := toBits_lt_val hq
        have vx := toBits_lt_val (x.val_lt.trans hq)
        have vd := toBits_lt_val (d.val_lt.trans hq)
        rw [run_mmAdd _ cr (by intro he; have := congrArg List.length he; simp [e,h3] at this; omega)
          (by simpa [e,h3,vq] using hw) (by simp [e,h3]) (by simp [e,h3])
          (by simpa [e,h3,vx,vq] using x.val_lt) (by simpa [e,h3,vd,vq] using d.val_lt)]
        simp [e,h7,h3,hd,addModW,ZMod.val_add,vx,vd,vq]
      let t := run (NumberKit.frameMoveN 1 4 w) (run mmAdd r)
      have et : t=Function.update (Function.update (Function.update r 4 (toBits w (x+d).val))
         1 (s 1++NumberKit.frameBody (toBits w (x+d).val))) 4 [] := by
        dsimp only [t]
        rw [upr,NumberKit.run_frameMoveN (by decide : (1:Fin 20)≠4) _ _ (by simp)]
        simp [e,List.take_of_length_le (show (toBits w (x+d).val).length≤w by simp),List.drop_eq_nil_of_le (show (toBits w (x+d).val).length≤w by simp)]
      have ct : Clean t := by rw [et]; repeat first | apply keep _ (by decide) | exact cr
      have hh := ih xs (by simpa using h) t (by simp [et,e]) (by simp [et,e,h3]) (by simp [et,e,h7]) ct
      change let v := run (shiftP w ds) t; _
      obtain ⟨a,b,c,f,g⟩ := hh
      refine ⟨?_,b.trans (by simp [et,e]),c.trans (by simp [et,e]),f.trans (by simp [et,e]),g⟩
      change (shiftP w ds).run t 1 = _
      rw [a,et]
      simp [translated,words,NumberKit.frame_eq,NumberKit.frameBody,List.append_assoc]

theorem jobs_run (w : ℕ) (hw : 2*q≤2^w) (xs : List (ZMod q)) (ds : List (List (ZMod q)))
    (hd : ∀ d∈ds, xs.length=d.length) (s : Store 20)
    (h3 : s 3=toBits w q) (h7 : s 7=[true]) (h8 : s 8=words w xs) (hc : Clean s) :
    run (jobs w ds) s 1 = s 1 ++ encodeTuple (ds.map (translated w xs)) := by
  induction ds generalizing s with
  | nil => simp [jobs,encodeTuple_nil]
  | cons d ds ih =>
    let r := Function.update s 0 (s 8)
    obtain ⟨e1,e3,e7,e8,ec⟩ := shift_run w hw xs d (hd d (by simp)) r (by simp [r,h8])
      (by simp [r,h3]) (by simp [r,h7]) (keep hc (by decide : (0:Fin 20).val<9) _)
    simp only [jobs,run_seq,run_prim,Prim.apply]
    rw [ih (fun y hy => hd y (by simp [hy])) _ (e3.trans (by simp [r,h3])) (e7.trans (by simp [r,h7]))
      (e8.trans (by simp [r,h8])) ec,e1]
    simp [r,encodeTuple_cons,List.append_assoc]

theorem shift_flags (w : ℕ) (ds : List (ZMod q)) : (shiftP w ds).WF ∧ (shiftP w ds).CoinFree := by
  induction ds with
  | nil => exact ⟨trivial,rfl⟩
  | cons d ds ih =>
    have a := NumberKit.coinFree_moveN (4:Fin 20) 0 w
    have b := coinFree_putW (5:Fin 20) (toBits w d.val)
    have c : mmAdd.CoinFree := rfl
    have f := NumberKit.coinFree_frameMoveN (1:Fin 20) 4 w
    exact ⟨⟨⟨trivial,NumberKit.wf_moveN ..,wf_putW ..⟩,wf_of_wfB (by decide),NumberKit.wf_frameMoveN ..,ih.1⟩,
      by simpa [shiftP,readP,CoinFree,coinFreeB] using And.intro (And.intro a b) (And.intro c (And.intro f ih.2))⟩

theorem jobs_flags (w : ℕ) (ds : List (List (ZMod q))) : (jobs w ds).WF ∧ (jobs w ds).CoinFree := by
  induction ds with
  | nil => exact ⟨trivial,rfl⟩
  | cons d ds ih =>
    exact ⟨⟨trivial,(shift_flags w d).1,ih.1⟩,by simpa [jobs,CoinFree,coinFreeB] using And.intro (shift_flags w d).2 ih.2⟩

theorem law (w : ℕ) (hw : 2*q≤2^w) (xs : List (ZMod q)) (ds : List (List (ZMod q)))
    (hd : ∀ d∈ds, xs.length=d.length) :
    (machine w xs.length ds).run (words w xs) = PMF.pure (encodeTuple (ds.map (translated w xs))) := by
  have h := jobs_flags w ds
  have f : (program w ds).WF := ⟨wf_putW ..,wf_putW ..,h.1⟩
  have c : (program w ds).CoinFree := by
    simpa [program,CoinFree,coinFreeB] using And.intro (coinFree_putW (3:Fin 20) (toBits w q))
      (And.intro (coinFree_putW (7:Fin 20) [true]) h.2)
  rw [machine,run_toMachine _ f _ _ _ _ (by simp [words,List.length_flatMap,Nat.mul_comm]),law_eq_run_of_coinFree _ c,PMF.pure_map]
  apply congrArg PMF.pure
  simp only [program,run_seq,run_putW]
  rw [jobs_run w hw xs ds hd _ (by simp) (by simp) (by simp [inputStore])]
  · simp [inputStore]
  · repeat first | apply keep _ (by decide)
    intro i hi
    have ne : i≠8 := fun e => by subst i; simp at hi
    simp [inputStore,ne]

def rowCount (w l : ℕ) := l*(6*w+6)+1
def work (w : ℕ) (ds : List (List (ZMod q))) := (ds.map (fun d => 1+rowCount w d.length)).sum+1
def sizeBound (w : ℕ) (ds : List (List (ZMod q))) := w+1+(2+work w ds)

theorem shiftFits (w : ℕ) (ds : List (ZMod q)) : Fits (shiftP w ds) (rowCount w ds.length) := by
  induction ds with
  | nil => exact loopFits (p := .prim (.snoc 1 false)) trivial (by simp [rowCount,pcount])
  | cons d ds ih =>
    have mv := NextBitHandler.moveFlags (4:Fin 20) 0 w
    have rd : Fits (readP w d.val) (3*w+4) := loopFits (p := readP w d.val)
      ⟨trivial,mv.1,loopFree_putW ..⟩ (by simp [readP,pcount,mv.2]; omega)
    have fr := loopFits (DHM.lf_frameMoveN (1:Fin 20) 4 w) (DHM.pcount_frameMoveN ..).le
    convert seqFits rd (seqFits addFits (seqFits fr ih)) using 1 <;> first | rfl | skip
    simp only [List.length_cons,rowCount,Nat.succ_mul]; omega

theorem jobsFits (w : ℕ) (ds : List (List (ZMod q))) : Fits (jobs w ds) (work w ds) := by
  induction ds with
  | nil => exact loopFits (p := nop 1) trivial le_rfl
  | cons d ds ih =>
    have cp : Fits (.prim (.copy 0 8)) 1 := loopFits (p := .prim (.copy 0 8)) trivial le_rfl
    convert seqFits cp (seqFits (shiftFits w d) ih) using 1 <;> first | rfl | skip
    simp only [work,List.map_cons,List.sum_cons]; omega

def budget (w l : ℕ) (ds : List (List (ZMod q))) :=
  let L := w*l
  let c := sizeBound w ds
  let S := 4100*c+4
  2*L+2+c*(400*(L+c+1)^2)+(2*(L+c)+2)+6*S*3^20*Machine.entryBits 20 S 0

theorem cost (w l : ℕ) (ds : List (List (ZMod q))) : (machine w l ds).cost≤budget w l ds := by
  let L := w*l
  let c := sizeBound w ds
  have f : Fits (program w ds) c := seqFits
    (loopFits (loopFree_putW ..) (by simp [pcount_putW]))
    (seqFits (loopFits (loopFree_putW ..) (by simp [pcount_putW])) (jobsFits w ds))
  have hs : (program w ds).size+4≤4100*c+4 := by have := f.1; omega
  have he : Machine.entryBits 20 ((program w ds).size+4) 0 ≤ Machine.entryBits 20 (4100*c+4) 0 := by
    have := Nat.size_le_size hs; simp only [Machine.entryBits] at *; omega
  have ⟨ll,tt⟩ := f.2 L
  simp only [machine,cost_toMachine,totalTime,budget,pow_zero,Nat.mul_one]
  gcongr <;> first | exact he | exact hs | exact ll | exact tt

end Foundations.SubsetSumJobs
