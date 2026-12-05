import Definitions.Def_Foundations_Cascade_PrefixTest

/-! # Scanning the accepted cascade query history for prefix conflicts

The history tape contains consecutive frames of accepted encoded queries.
Only a strict prefix is rejected: an equal query proceeds to the reply cache.
-/
namespace Foundations.Cascade.HistoryScan
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM GlueP ElGamalM

abbrev Word := List Bool

theorem scan_other (m : ℕ) (s : Store 42) (i : Fin 42)
    (h1 : i ≠ 26) (h2 : i ≠ 27) (h3 : i ≠ 28) :
    run (PrefixTest.scan m) s i = s i := by
  induction m generalizing s with
  | zero =>
    simp only [PrefixTest.scan,PrefixTest.endP,run_seq,run_ifBlank,run_prim]
    split_ifs <;> simp [run_nop,run_prim,Prim.apply,h3]
  | succ m ih =>
    rw [PrefixTest.scan,run_seq,ih]
    let x := s 26
    let y := s 27
    have hv : PrefixTest.view s x y = s := by simp [PrefixTest.view,x,y]
    rw [← hv,PrefixTest.run_step]
    simp [PrefixTest.view,h1,h2]

def loop (m : ℕ) : ℕ → Prog 42
  | 0 => .prim (.clear 41)
  | t+1 => .ifBlank 12 (.prim (.clear 41))
      (.prim (.clear 27) ⨾ rdN 27 12 8 (m+1) ⨾ .prim (.copy 26 10) ⨾ PrefixTest.scan m ⨾
        .ifBlank 28 (loop m t) (.prim (.copy 41 28)))

open Classical in
theorem run_loop (m t : ℕ) (s : Store 42) (x : Word) (ys : List Word)
    (hx : s 10 = x) (hr : s 12 = encodeTuple ys) (hd : s 8 = [])
    (ht : ys.length ≤ t) (hw : ∀ y∈ys,y.length ≤ m) :
    run (loop m t) s 41 = PrefixTest.flag (∃ y∈ys,PrefixTest.conflict x y) := by
  classical
  induction t generalizing s ys with
  | zero =>
    obtain rfl : ys = [] := List.length_eq_zero_iff.mp (by omega)
    simp [loop,run_prim,Prim.apply,PrefixTest.flag]
  | succ t ih =>
    cases ys with
    | nil => simp [loop,hr,encodeTuple_nil,run_ifBlank,run_prim,Prim.apply,PrefixTest.flag]
    | cons y ys =>
      have hy := hw y (by simp)
      rw [loop,run_ifBlank,if_neg (by simp [hr,encodeTuple_cons,MultiTapeTM.frame]),run_seq,run_prim,
        run_seq,run_rdN (by decide) (by decide) (by decide) y (encodeTuple ys) (m+1) _
          (by simp [Prim.apply,hr,encodeTuple_cons]) (by simp [Prim.apply,hd]) (by omega),
        run_seq,run_prim,run_seq]
      generalize he : Prim.apply (.copy (26 : Fin 42) 10) _ = u
      have hu (j : Fin 42) : u j = if j=26 then x else if j=12 then encodeTuple ys else
          if j=27 then y else s j := by
        simp [← he,Prim.apply,Function.update_apply,hx]
      have hv : PrefixTest.view u x y = u := by
        funext j
        by_cases h : j=26 <;> by_cases h' : j=27 <;> simp [PrefixTest.view,hu,Function.update_apply,h,h']
      have hv' := PrefixTest.run_scan m u x y ((Nat.min_le_right ..).trans hy)
      rw [hv] at hv'
      rw [run_ifBlank,hv']
      by_cases hc : PrefixTest.conflict x y
      · simp [PrefixTest.flag,hc,run_prim,Prim.apply,hv']
      · simp only [PrefixTest.flag,hc,ite_false,ite_true] at hv' ⊢
        rw [ih _ ys (by rw [scan_other m u 10 (by decide) (by decide) (by decide)];simp [hu,hx])
          (by rw [scan_other m u 12 (by decide) (by decide) (by decide)];simp [hu])
          (by rw [scan_other m u 8 (by decide) (by decide) (by decide)];simp [hu,hd])
          (by simpa using ht) (fun z hz => hw z (by simp [hz]))]
        simp [PrefixTest.flag,hc]

theorem lf_loop (m t : ℕ) : (loop m t).LoopFree := by
  induction t with
  | zero => trivial
  | succ t ih => exact ⟨trivial,trivial,lf_rdN ..,trivial,PrefixTest.scan_lf _,ih,trivial⟩

theorem cf_loop (m t : ℕ) : (loop m t).CoinFree := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := PrefixTest.scan_cf m
    have h' := cf_rdN (27 : Fin 42) 12 8 (m+1)
    simpa [loop,Prog.CoinFree,Prog.coinFreeB,ih,h,h'] using
      (show (rdN (27 : Fin 42) 12 8 (m+1)).coinFreeB = true ∧
        (PrefixTest.scan m).coinFreeB = true ∧ (loop m t).coinFreeB = true from ⟨h',h,ih⟩)

theorem count_loop (m t : ℕ) : pcount (loop m t) =
    t*(8*(m+1)+m*pcount PrefixTest.stepP+pcount PrefixTest.endP+8)+1 := by
  induction t with
  | zero => simp [loop,pcount]
  | succ t ih => simp only [loop,pcount,pcount_rdN,PrefixTest.scan_count,ih]; ring

def cap (m t : ℕ) := 2*m+2*(t*(2*m+1))+2
noncomputable def machine (m t : ℕ) := parseM [10,12] (loop m t) (cap m t+1) (cap m t)

open Classical in
theorem run_machine (m t : ℕ) (x : Word) (ys : List Word) (hx : x.length ≤ m)
    (ht : ys.length ≤ t) (hw : ∀ y∈ys,y.length ≤ m) :
    (machine m t).run (encodeTuple [x,encodeTuple ys]) =
      PMF.pure (PrefixTest.flag (∃ y∈ys,PrefixTest.conflict x y)) := by
  have hy := (Glue.length_encodeTuple_le ys m hw).trans (Nat.mul_le_mul_right _ ht)
  have hn : (encodeTuple [x,encodeTuple ys]).length ≤ cap m t := by rw [PRFMAC.length_two]; unfold cap; omega
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (lf_loop ..) (cf_loop ..) _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro w (rfl|rfl) <;> unfold cap <;> omega) hn,
    run_loop m t _ x ys rfl rfl rfl ht hw]

theorem cost_machine (m t : ℕ) : (machine m t).cost ≤ GGMHM.KM *
    (cap m t + 2*(8*(cap m t+1)+2)+(t*(8*(m+1)+m*pcount PrefixTest.stepP+pcount PrefixTest.endP+8)+1)+2)^2 := by
  apply (cost_parseM_le _ (lf_loop m t) _ _).trans
  simp [count_loop]

end Foundations.Cascade.HistoryScan
