import Definitions.Def_Foundations_PrimeShamirTapeBudget

/-! Batched prime-field linear forms, §§22.1 and 22.5. Each public row has
one coefficient per input bit. The twenty-tape program saves its input,
evaluates each row with the modular accumulator, and concatenates all
fixed-width outputs. An optional suffix of fair bits supplies dealer coins. -/
namespace Foundations.PrimeShamirTape
open SigabaNeo SigabaNeo.Tape Prog SigabaNeo.Lattices.Algo Cslib SubsetSumVerifyTape
variable {q n : ℕ} [NeZero q]
abbrev Row (q n : ℕ) := Fin n → ZMod q

def line (w : ℕ) (a : Row q n) : Prog 20 :=
  .prim (.copy 0 8) ⨾ .prim (.clear 1) ⨾ putW 4 (toBits w 0) ⨾ putW 6 (weights w a) ⨾
    scan w n ⨾ NumberKit.moveN 2 4 w

def lines (w : ℕ) : List (Row q n) → Prog 20
  | [] => nop 2
  | a::as => line w a ⨾ lines w as

def matrix (w : ℕ) (as : List (Row q n)) : Prog 20 :=
  .prim (.copy 8 0) ⨾ putW 3 (toBits w q) ⨾ lines w as

def value (w : ℕ) (as : List (Row q n)) (x : BitString n) :=
  (as.map (fun a => toBits w (BitString.SubsetSum.hash a x).val)).flatten

theorem line_law {w : ℕ} (hw : 2*q≤2^w) (a : Row q n) (x : BitString n) (s : Store 20)
    (h8 : s 8=List.ofFn x) (h3 : s 3=toBits w q) (hc : Clean s) :
    let v := run (line w a) s
    v 2=s 2++toBits w (BitString.SubsetSum.hash a x).val ∧ v 8=s 8 ∧ v 3=s 3 ∧ Clean v := by
  let u := Function.update (Function.update (Function.update (Function.update s (0:Fin 20) (s 8)) 1 []) 4 (toBits w 0)) 6 (weights w a)
  obtain ⟨_,_,hs2,hs3,hs4,hs8,hsC⟩ := scan_law hw n a x u [] 0
    (by simp [u,h8]) (by simp [u,h3]) (by simp [u]) (by simp [u])
    (by dsimp [u]; repeat first | apply keep _ (by decide) | exact hc)
  simp only [line,run_seq,run_prim,Prim.apply,run_putW,NumberKit.run_moveN (by decide : (2:Fin 20)≠4)]
  change let t := run (scan w n) u; let v := Function.update (Function.update t 2 (t 2++(t 4).take w)) 4 ((t 4).drop w); _
  dsimp only
  refine ⟨?_,?_,?_,keep (keep hsC (by decide : (2:Fin 20).val<9) _) (by decide : (4:Fin 20).val<9) _⟩
  · simp [hs2,hs4,u]
  · simpa [u] using hs8
  · simpa [u] using hs3

theorem lines_law {w : ℕ} (hw : 2*q≤2^w) (as : List (Row q n)) (x : BitString n) (s : Store 20)
    (h8 : s 8=List.ofFn x) (h3 : s 3=toBits w q) (hc : Clean s) :
    run (lines w as) s 2=s 2++value w as x := by
  induction as generalizing s with
  | nil => simp [lines,value,run_nop]
  | cons a as ih =>
    obtain ⟨h2,h8',h3',hc'⟩ := line_law hw a x s h8 h3 hc
    rw [lines,run_seq,ih _ (h8'.trans h8) (h3'.trans h3) hc',h2]
    simp [value,List.append_assoc]

theorem matrix_law {w : ℕ} (hw : 2*q≤2^w) (as : List (Row q n)) (x : BitString n) (s : Store 20)
    (h0 : s 0=List.ofFn x) (h2 : s 2=[]) (hc : Clean s) :
    run (matrix w as) s 2=value w as x := by
  simp only [matrix,run_seq,run_prim,Prim.apply,run_putW]
  rw [lines_law hw as x _ (by simp [h0]) (by simp) (keep (keep hc (by decide : (8:Fin 20).val<9) _) (by decide : (3:Fin 20).val<9) _)]
  simp [h2]

theorem lines_flags (w : ℕ) (as : List (Row q n)) : (lines w as).WF ∧ (lines w as).CoinFree := by
  induction as with
  | nil => exact ⟨trivial,rfl⟩
  | cons a as ih =>
    have ⟨wf,cf⟩ := scan_flags w n
    refine ⟨⟨⟨trivial,trivial,wf_putW ..,wf_putW ..,wf,NumberKit.wf_moveN ..⟩,ih.1⟩,?_⟩
    have f := NumberKit.coinFree_moveN (2:Fin 20) 4 w
    have z := coinFree_putW (4:Fin 20) (toBits w 0)
    have a' := coinFree_putW (6:Fin 20) (weights w a)
    simpa [lines,line,CoinFree,coinFreeB] using And.intro (And.intro z ⟨a',cf,f⟩) ih.2

theorem matrix_flags (w : ℕ) (as : List (Row q n)) : (matrix w as).WF ∧ (matrix w as).CoinFree := by
  obtain ⟨h,c⟩ := lines_flags w as
  exact ⟨⟨trivial,wf_putW ..,h⟩,by simpa [matrix,CoinFree,coinFreeB] using And.intro (coinFree_putW (3:Fin 20) (toBits w q)) c⟩

def lineCost (w n : ℕ) := 2+(w+1)+(n*w+1)+scanCount w n+(2*w+1)
def work (w n m t : ℕ) := 3*t+1+(w+2)+(m*lineCost w n+1)

theorem lines_fits (w : ℕ) (as : List (Row q n)) : Fits (lines w as) (as.length*lineCost w n+1) := by
  induction as with
  | nil => exact loopFits (p := nop 2) trivial (by simp [nop,pcount])
  | cons a as ih =>
    have hm := NextBitHandler.moveFlags (2:Fin 20) 4 w
    have hl : (weights w a).length=n*w := by simp [weights,List.length_flatten,List.map_ofFn,Function.comp_def]
    have f : SubsetSumVerifyTape.Fits (putW (4:Fin 20) (toBits w 0)) (w+1) :=
      loopFits (loopFree_putW ..) (by simp [pcount_putW])
    have g : SubsetSumVerifyTape.Fits (putW (6:Fin 20) (weights w a)) (n*w+1) :=
      loopFits (loopFree_putW ..) (by simp [pcount_putW,hl])
    have h : SubsetSumVerifyTape.Fits (line w a) (lineCost w n) := by
      have fc := seqFits (loopFits (p := .prim (.copy (0:Fin 20) 8)) trivial (c := 1) le_rfl)
        (seqFits (loopFits (p := .prim (.clear (1:Fin 20))) trivial (c := 1) le_rfl)
        (seqFits f (seqFits g (seqFits (scanFits w n) (loopFits hm.1 hm.2.le)))))
      convert fc using 1 <;> first | rfl | unfold lineCost; omega
    convert seqFits h ih using 1 <;> first | rfl | skip
    simp [Nat.succ_mul]; omega

noncomputable def sampler (w input t : ℕ) (as : List (Row q n)) :=
  (DHM.coinsP (0:Fin 20) 7 t ⨾ matrix w as).toMachine 0 2 input

theorem law {w : ℕ} (hw : 2*q≤2^w) (as : List (Row q n)) (u : List Bool) (t : ℕ) (h : u.length+t=n) :
    (sampler w u.length t as).run u = (BitString.uniformList t).map
      (fun v => value w as (fun i => (u++v)[i.val]?.getD false)) := by
  have fl := matrix_flags w as
  rw [sampler,run_toMachine (DHM.coinsP (0:Fin 20) 7 t ⨾ matrix w as) ⟨DHM.wf_coinsP ..,fl.1⟩ _ _ _ _ le_rfl,law_seq,
    DHM.law_coinsP (by decide : (0:Fin 20) ≠ 7) _ _ (by simp [inputStore]),PMF.map_bind]
  rw [PMF.bind_map,← PMF.bind_pure_comp]
  apply Schnorr.bind_congr_on_support
  intro v hv
  have hl := BitString.length_of_mem_support_uniformList hv
  simp only [law_eq_run_of_coinFree _ fl.2,PMF.pure_map]
  apply congrArg PMF.pure
  apply matrix_law hw
  · simp [inputStore]; apply List.ext_getElem <;> simp_all
  · simp [inputStore]
  · apply keep _ (by decide : (0:Fin 20).val<9)
    intro i hi; simp [inputStore,show i≠0 by intro he; subst i; contradiction]

theorem cost (w input t : ℕ) (as : List (Row q n)) :
    (sampler w input t as).cost ≤ 1000000000000000000*(input+work w n as.length t+10)^3 := by
  apply compiled
  have cg := loopFits (DHM.lf_coinsP (0:Fin 20) 7 t) (DHM.pcount_coinsP ..).le
  have f : SubsetSumVerifyTape.Fits (putW (3:Fin 20) (toBits w q)) (w+1) :=
    loopFits (loopFree_putW ..) (by simp [pcount_putW])
  have res := seqFits cg (seqFits (loopFits (p := .prim (.copy (8:Fin 20) 0)) trivial (c := 1) le_rfl)
    (seqFits f (lines_fits w as)))
  convert res using 1 <;> first | rfl | unfold work; omega

end Foundations.PrimeShamirTape
