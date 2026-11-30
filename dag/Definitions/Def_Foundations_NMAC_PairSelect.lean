import Definitions.Def_Foundations_GlueP

/-! # Selecting two distinct ordered entries of an encoded NMAC query table -/
namespace Foundations.NMAC.PairSelect
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.ElGamalM Foundations.EtMR Foundations.GlueP Foundations.GGMHM

/-- Tape 2 contains the remaining framed entries. Tape 1 counts entries to skip,
and tape 3 counts down alongside it for the second selection. -/
def skipStep (B : ℕ) : Prog 42 :=
  .ifBlank 1 (Prog.nop 1) (.ifBlank 2 (Prog.nop 2)
    (rdN 4 2 5 B ⨾ .prim (.clear 4) ⨾ .prim (.tail 1) ⨾ .prim (.tail 3)))

def skipP (B : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 1
  | m+1 => skipStep B ⨾ skipP B m

def Ready (s : Store 42) (ws : List (List Bool)) (i j : ℕ) : Prop :=
  s 1 = unary i ∧ s 2 = encodeTuple ws ∧ s 3 = unary j ∧ s 4 = [] ∧ s 5 = []

private theorem ready_step (B : ℕ) (s : Store 42) (w : List Bool) (ws : List (List Bool))
    (i j : ℕ) (h : Ready s (w :: ws) (i+1) j) (hw : w.length < B) :
    Ready (run (skipStep B) s) ws i (j-1) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have hi : s 1 ≠ [] := by rw [h1]; simp [unary,List.replicate_succ]
  have ht : s 2 ≠ [] := by
    rw [h2,encodeTuple_cons]; simp [MultiTapeTM.frame]
  rw [skipStep,run_ifBlank,if_neg hi,run_ifBlank,if_neg ht,run_seq,
    run_rdN (by decide) (by decide) (by decide) w (encodeTuple ws) B s
      (by rw [h2,encodeTuple_cons]) h5 hw]
  cases j <;> simp [Ready,run_seq,run_prim,Prim.apply,Function.update_apply,h1,h3,h5,
    unary,List.replicate_succ]

theorem run_skipP (B m : ℕ) (s : Store 42) (ws : List (List Bool)) (i j : ℕ)
    (hi : i ≤ m) (h : Ready s ws i j) (hw : ∀ w ∈ ws, w.length < B) :
    Ready (run (skipP B m) s) (ws.drop i) (i-ws.length) (j-min i ws.length) := by
  induction m generalizing s ws i j with
  | zero =>
    obtain rfl : i = 0 := by omega
    simpa [skipP] using h
  | succ m ih =>
    rw [skipP,run_seq]
    cases i with
    | zero =>
      have hs : run (skipStep B) s = s := by simp [skipStep,run_ifBlank,h.1,unary]
      rw [hs]
      exact ih _ _ 0 _ (by omega) h hw
    | succ i =>
      cases ws with
      | nil =>
        have hs : run (skipStep B) s = s := by
          simp [skipStep,run_ifBlank,h.1,h.2.1,unary,List.replicate_succ,encodeTuple_nil]
        rw [hs]
        have idle (k : ℕ) : run (skipP B k) s = s := by
          induction k with
          | zero => simp [skipP]
          | succ k hk => simp [skipP,run_seq,hs,hk]
        simpa [idle] using h
      | cons w ws =>
        have hh := ih _ ws i (j-1) (by omega) (ready_step B s w ws i j h (hw _ (by simp)))
          (fun v hv => hw v (by simp [hv]))
        simpa [Nat.sub_sub,Nat.add_comm,Nat.add_min_add_right] using hh

theorem skipP_lf (B : ℕ) : ∀ m, (skipP B m).LoopFree
  | 0 => trivial
  | m+1 => ⟨⟨trivial,trivial,lf_rdN ..,trivial,trivial,trivial⟩,skipP_lf B m⟩

theorem skipP_cf (B : ℕ) : ∀ m, (skipP B m).CoinFree
  | 0 => rfl
  | m+1 => by
    have hc := cf_rdN (4 : Fin 42) 2 5 B
    simp only [skipP,skipStep,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true] at *
    exact ⟨⟨rfl,rfl,hc,trivial,trivial,trivial⟩,skipP_cf B m⟩

theorem skipP_count (B : ℕ) : ∀ m, pcount (skipP B m) = m*(8*B+9)+1
  | 0 => by simp [skipP,Prog.nop,pcount]
  | m+1 => by simp [skipP,skipStep,Prog.nop,pcount,pcount_rdN,skipP_count B m]; ring

private theorem skip_other (B m : ℕ) (s : Store 42) (r : Fin 42) (h : 5 < r.val) :
    run (skipP B m) s r = s r := by
  apply run_eq_of_preserves _ (skipP_cf ..)
  have hr (v : Fin 42) (hv : v.val ≤ 5) : r ≠ v := by intro e; subst e; omega
  induction m with
  | zero => simpa [skipP,Prog.nop,Preserves,Prim.writes] using hr 1 (by decide)
  | succ m ih =>
    refine ⟨?_,ih⟩
    simp only [skipStep,Prog.nop,Preserves]
    exact ⟨by simp [Prim.writes,hr _ (by decide : (1 : Fin 42).val ≤ 5)],
      by simp [Prim.writes,hr _ (by decide : (2 : Fin 42).val ≤ 5)],
      rdN_preserves (hr _ (by decide)) (hr _ (by decide)) (hr _ (by decide)) _,
      by simp [Prim.writes,hr _ (by decide : (4 : Fin 42).val ≤ 5)],
      by simp [Prim.writes,hr _ (by decide : (1 : Fin 42).val ≤ 5)],
      by simp [Prim.writes,hr _ (by decide : (3 : Fin 42).val ≤ 5)]⟩

def finishP (B : ℕ) : Prog 42 :=
  .ifBlank 2 (Prog.nop 2) (rdN 7 2 5 B ⨾ frmL 41 B [6,7])

def selected (x : List Bool) : List (List Bool) → List Bool
  | [] => []
  | y :: _ => encodeTuple [x,y]

private theorem run_finishP (B : ℕ) (s : Store 42) (ws : List (List Bool)) (x : List Bool)
    (h2 : s 2 = encodeTuple ws) (h5 : s 5 = []) (h6 : s 6 = x) (h7 : s 7 = [])
    (ho : s 41 = []) (hx : x.length < B) (hw : ∀ w ∈ ws, w.length < B) :
    run (finishP B) s 41 = selected x ws := by
  cases ws with
  | nil => simp [selected,finishP,run_ifBlank,h2,encodeTuple_nil,ho]
  | cons y ys =>
    have hn : s 2 ≠ [] := by simp [h2,encodeTuple_cons,MultiTapeTM.frame]
    have hy := hw y (by simp)
    rw [finishP,run_ifBlank,if_neg hn,run_seq,run_rdN (by decide) (by decide) (by decide)
      y (encodeTuple ys) B s (by rw [h2,encodeTuple_cons]) h5 hy]
    rw [run_frmL _ _ _ _ (by decide) (by decide) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro a (rfl|rfl) <;> simp [Function.update_apply,h6,h7] <;> omega)]
    simp [selected,Function.update_apply,ho,h6,h7]

def secondP (B m : ℕ) : Prog 42 :=
  rdN 6 2 5 B ⨾ .prim (.copy 1 3) ⨾ .prim (.tail 1) ⨾ skipP B m ⨾ finishP B

def selectP (B m : ℕ) : Prog 42 :=
  skipP B m ⨾ .ifBlank 2 (Prog.nop 2) (.ifBlank 3 (Prog.nop 3) (secondP B m))

private theorem run_secondP (B m : ℕ) (s : Store 42) (x : List Bool) (xs : List (List Bool))
    (j : ℕ) (hj : j ≤ m) (h : Ready s (x::xs) 0 (j+1)) (h6 : s 6 = [])
    (h7 : s 7 = []) (ho : s 41 = []) (hw : ∀ w ∈ x::xs, w.length < B) :
    run (secondP B m) s 41 = selected x (xs.drop j) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have hx := hw x (by simp)
  rw [secondP,run_seq,run_rdN (by decide) (by decide) (by decide) x (encodeTuple xs) B s
    (by rw [h2,encodeTuple_cons]) h5 hx,run_seq,run_prim,run_seq,run_prim,run_seq]
  generalize hss : Prim.apply (.tail (1 : Fin 42)) _ = ss
  have hs : Ready ss xs j (j+1) := by
    simp [← hss,Ready,Prim.apply,Function.update_apply,h3,h4,h5,unary,List.replicate_succ]
  have hr := run_skipP B m ss xs j (j+1) hj hs (fun w h => hw w (by simp [h]))
  rw [run_finishP B _ (xs.drop j) x hr.2.1 hr.2.2.2.2
    (by rw [skip_other _ _ _ _ (by decide)]; simp [← hss,Prim.apply,Function.update_apply,h6])
    (by rw [skip_other _ _ _ _ (by decide)]; simp [← hss,Prim.apply,Function.update_apply,h7])
    (by rw [skip_other _ _ _ _ (by decide)]; simp [← hss,Prim.apply,Function.update_apply,ho])
    hx (fun w h => hw w (List.mem_cons_of_mem _ (List.mem_of_mem_drop h)))]

def pairWord (ws : List (List Bool)) (i j : ℕ) : List Bool :=
  if h : i < j ∧ j < ws.length then encodeTuple [ws[i],ws[j]] else []

theorem run_selectP (B m : ℕ) (s : Store 42) (ws : List (List Bool)) (i j : ℕ)
    (hi : i ≤ m) (hj : j ≤ m) (h : Ready s ws i j) (h6 : s 6 = []) (h7 : s 7 = [])
    (ho : s 41 = []) (hw : ∀ w ∈ ws, w.length < B) :
    run (selectP B m) s 41 = pairWord ws i j := by
  rw [selectP,run_seq]
  let u := run (skipP B m) s
  have hh := run_skipP B m s ws i j hi h hw
  have hu6 : u 6 = [] := (skip_other B m s _ (by decide)).trans h6
  have hu7 : u 7 = [] := (skip_other B m s _ (by decide)).trans h7
  have huo : u 41 = [] := (skip_other B m s _ (by decide)).trans ho
  by_cases hin : i < ws.length
  · rw [List.drop_eq_getElem_cons hin, Nat.sub_eq_zero_of_le hin.le,min_eq_left hin.le] at hh
    have hne : u 2 ≠ [] := by
      change (run (skipP B m) s) 2 ≠ []
      rw [hh.2.1,encodeTuple_cons]; simp [MultiTapeTM.frame]
    rw [run_ifBlank,if_neg hne,run_ifBlank]
    by_cases hij : i < j
    · have he : j-i = (j-i-1)+1 := by omega
      rw [he] at hh
      have hn : u 3 ≠ [] := by simp [u,hh.2.2.1,unary,List.replicate_succ]
      rw [if_neg hn,run_secondP B m u _ _ _ (by omega) hh hu6 hu7 huo
        (by rw [← List.drop_eq_getElem_cons hin]; exact fun v hv => hw v (List.mem_of_mem_drop hv))]
      rw [List.drop_drop,show i+1+(j-i-1)=j by omega]
      by_cases hjn : j < ws.length
      · rw [List.drop_eq_getElem_cons hjn,pairWord,dif_pos ⟨hij,hjn⟩]; rfl
      · rw [List.drop_eq_nil_of_le (by omega),pairWord,dif_neg (by omega)]; rfl
    · have hj0 : j-i = 0 := by omega
      have hnil : u 3 = [] := by simpa [u,hh.2.2.1,hj0,unary]
      rw [if_pos hnil,run_nop,pairWord,dif_neg (by omega)]
      exact huo
  · have hnil : u 2 = [] := by simpa [u,hh.2.1,List.drop_eq_nil_of_le (by omega : ws.length ≤ i),encodeTuple_nil]
    rw [run_ifBlank,if_pos hnil,run_nop,pairWord,dif_neg (by omega)]
    exact huo
theorem selectP_lf (B m : ℕ) : (selectP B m).LoopFree :=
  ⟨skipP_lf ..,trivial,trivial,lf_rdN ..,trivial,trivial,skipP_lf ..,trivial,lf_rdN ..,lf_frmL ..⟩

theorem selectP_cf (B m : ℕ) : (selectP B m).CoinFree := by
  have hs := skipP_cf B m
  have h6 := cf_rdN (6 : Fin 42) 2 5 B
  have h7 := cf_rdN (7 : Fin 42) 2 5 B
  have hf := cf_frmL (41 : Fin 42) B [6,7]
  simp only [selectP,secondP,finishP,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true] at *
  exact ⟨hs,rfl,rfl,h6,trivial,trivial,hs,rfl,h7,hf⟩

theorem selectP_count (B m : ℕ) :
    pcount (selectP B m) = 2*(m*(8*B+9)+1)+26*B+17 := by
  simp [selectP,secondP,finishP,Prog.nop,pcount,pcount_frmL,pcount_rdN,skipP_count]
  ring

noncomputable def selectM (B m N : ℕ) : Machine := parseM [1,3,2] (selectP B m) (N+1) N

theorem run_selectM (B m N i j : ℕ) (ws : List (List Bool))
    (hi : i ≤ m) (hj : j ≤ m) (hw : ∀ w ∈ ws, w.length < B)
    (hN : (encodeTuple [unary i,unary j,encodeTuple ws]).length ≤ N) :
    (selectM B m N).run (encodeTuple [unary i,unary j,encodeTuple ws]) =
      PMF.pure (pairWord ws i j) := by
  have hlen := hN
  rw [PRFMAC.length_three] at hlen
  rw [selectM,run_parseM _ (by unfold Reserved; decide) _ (selectP_lf ..) (selectP_cf ..) _ _ _
    rfl (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro w (rfl|rfl|rfl) <;> omega) hN,
    run_selectP _ _ _ ws i j hi hj ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl rfl rfl hw]

theorem cost_selectM (B m N : ℕ) : (selectM B m N).cost ≤
    KM*(N+3*(8*(N+1)+2)+(2*(m*(8*B+9)+1)+26*B+17)+2)^2 := by
  apply (cost_parseM_le _ (selectP_lf B m) _ _).trans
  simp [selectP_count]

end Foundations.NMAC.PairSelect
