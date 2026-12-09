import Definitions.Def_Foundations_DistinctECBCheck
import Definitions.Def_Foundations_DistinctECBTraversal

namespace Foundations.DistinctECBPairGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP EtMM EtMR ElGamalM
open DistinctECBAdmission DistinctECB.Game PRFOutputBlocks
abbrev W := List Bool

def selectWord (b : Bool) (x y : W) := if b then y else x
noncomputable def selected (n L : ℕ) (b : Bool) (q : W) :=
  (parse n L q).map fun z => (points (select z b)).flatten

private theorem length_points (n t : ℕ) (e : Fin t ↪ BitString n) : (points e).flatten.length=t*n := by
  rw [CBC.length_flatten_of n _ (by intro w hw;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw;exact PRF.funWord_length _)]
  simp [points]

theorem wire (n L : ℕ) (hn : 0<n) (b : Bool) (x y : W) :
    selected n L b (encodeTuple [x,y]) =
      if valid n L x && valid n L y && decide (x.length=y.length) then some (selectWord b x y) else none := by
  have hx := DistinctECBCheck.accepts n L hn x
  have hy := DistinctECBCheck.accepts n L hn y
  unfold selected parse
  rw [show decodeArgs 2 (encodeTuple [x,y])=some [x,y] from CPACipher.decodeArgs_encodeTuple [x,y]]
  cases ax : check n L x with
  | none => simp_all
  | some ux =>
    obtain ⟨t,e⟩ := ux
    cases ay : check n L y with
    | none => simp_all
    | some uy =>
      obtain ⟨u,f⟩ := uy
      have ex := (check_sound n L x _ ax).2
      have ey := (check_sound n L y _ ay).2
      have lx := (congrArg List.length ex).symm.trans (length_points ..)
      have ly := (congrArg List.length ey).symm.trans (length_points ..)
      by_cases he : u=t
      · subst u
        cases b <;> simp_all [selectWord,select]
      · have hne : x.length≠y.length := by
          intro eq
          exact he (Nat.eq_of_mul_eq_mul_right hn (ly.symm.trans (eq.symm.trans lx)))
        simp_all

theorem decode {n L : ℕ} {b : Bool} {q w : W} (h : selected n L b q=some w) :
    ∃ x y, q=encodeTuple [x,y] := by
  unfold selected parse at h
  cases eq : decodeArgs 2 q with
  | none => simp [eq] at h
  | some xs =>
    obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp (EtM.decodeArgs_some eq).1
    exact ⟨x,y,(EtM.decodeArgs_some eq).2.symm⟩

private theorem preserved (n t : ℕ) (i : Fin 42) (hi : 16 ≤ i.val ∧ i.val < 40) (s : Store 42) :
    (verify n t).run s i=s i := by
  have off (j : Fin 42) (hj : j.val < 16 ∨ 40 ≤ j.val) : i≠j := by rintro rfl;omega
  have p0 := off 0 (by decide)
  have p9 := off 9 (by decide)
  have p10 := off 10 (by decide)
  have p11 := off 11 (by decide)
  have p12 := off 12 (by decide)
  have p13 := off 13 (by decide)
  have p14 := off 14 (by decide)
  have p15 := off 15 (by decide)
  have p41 := off 41 (by decide)
  have scan (k : ℕ) (s : Store 42) : (search n k).run s i=s i := by
    induction k generalizing s with
    | zero => simp [search,run_putW,p41]
    | succ k ih =>
      simp only [search,run_ifBlank,run_seq,run_prim,run_mvL (by decide : (11:Fin 42)≠10),run_ifBit]
      split_ifs <;> simp [run_putW,ih,Prim.apply,Function.update_apply,p41,p12,p11,p10]
  induction t generalizing s with
  | zero => simp only [verify,run_ifBlank];split <;> simp [run_putW,p41]
  | succ t ih =>
    simp only [verify,run_ifBlank,run_seq,run_prim,run_mvL (by decide : (9:Fin 42)≠0),run_ifBit]
    split_ifs <;> simp [ih,scan,sizeTest,run_seq,run_putW,run_prim,Prim.apply,Function.update_apply,
      p41,p0,p9,p10,p13,p14,p15]

def eqLen : Prog 42 := .prim (.copy 7 16) ⨾ .prim (.carry EtMR.zeroOp 7 7) ⨾
  .prim (.copy 8 17) ⨾ .prim (.carry EtMR.zeroOp 8 8) ⨾ .prim (.eq 7 8 6)
def test (n L : ℕ) : Prog 42 := .prim (.copy 0 16) ⨾ verify n L ⨾ .ifBit 41
  (.prim (.copy 0 17) ⨾ verify n L ⨾ .ifBit 41 (eqLen ⨾ .prim (.copy 41 6)) (putW 41 [false]))
  (putW 41 [false])

theorem test_law (n L : ℕ) (s : Store 42) : (test n L).run s 41 =
    [valid n L (s 16) && valid n L (s 17) && decide ((s 16).length=(s 17).length)] := by
  let t := (verify n L).run (Function.update s 0 (s 16))
  let u := (verify n L).run (Function.update t 0 (t 17))
  have ht (i : Fin 42) (h : 16 ≤ i.val ∧ i.val < 40) : t i=s i := by
    dsimp only [t]
    rw [preserved _ _ _ h];exact Function.update_of_ne (by rintro rfl;norm_num at h) ..
  have hu (i : Fin 42) (h : 16 ≤ i.val ∧ i.val < 40) : u i=s i := by
    dsimp only [u]
    rw [preserved _ _ _ h,Function.update_of_ne (by rintro rfl;norm_num at h),ht _ h]
  have h₁ : t 41=[valid n L (s 16)] := verify_run .. 
  have h₂ : u 41=[valid n L (s 17)] := by simp [u,verify_run,ht 17 (by decide)]
  change ((.ifBit 41 _ _ : Prog 42).run t) 41=_
  rw [run_ifBit,h₁]
  cases a : valid n L (s 16) <;> simp [hd,run_putW]
  change (.ifBit 41 _ _ : Prog 42).run u 41=_
  rw [run_ifBit,h₂]
  cases b : valid n L (s 17) <;> simp [hd,eqLen,run_seq,run_prim,run_putW,Prim.apply,Function.update_apply,carryOp_zeroOp,
    hu 16 (by decide),hu 17 (by decide),List.replicate_inj]

theorem test_keep (n L : ℕ) (s : Store 42) (i : Fin 42) (h : 16 ≤ i.val ∧ i.val < 40) :
    (test n L).run s i=s i := by
  have off (j : Fin 42) (hj : j.val < 16 ∨ 40 ≤ j.val) : i≠j := by rintro rfl;omega
  simp only [test,run_seq,run_ifBit,run_putW,run_prim,eqLen]
  split_ifs <;> simp [run_seq,run_prim,Prim.apply,Function.update_apply,preserved _ _ _ h,off 41 (by decide),
    off 0 (by decide),off 7 (by decide),off 8 (by decide),off 6 (by decide)]

theorem flags (n L : ℕ) : (test n L).LoopFree ∧ (test n L).CoinFree := by
  have h := DistinctECBAdmission.flags n L
  have u := coinFree_putW (41:Fin 42) [false]
  simp only [CoinFree] at *
  simp [test,eqLen,LoopFree,coinFreeB,h.1,h.2,loopFree_putW,u]

end Foundations.DistinctECBPairGate
