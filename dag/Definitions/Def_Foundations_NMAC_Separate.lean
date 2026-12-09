import Definitions.Def_Foundations_NMAC_PairSample
import Definitions.Def_Foundations_Impl_GGM_HMain

/-! # Computing the separating NMAC block on tape -/
namespace Foundations.NMAC.Separate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.ElGamalM Foundations.EtMR Foundations.GlueP Foundations.GGMHM

/-- Consume one frame from each encoded message while both messages have a block. -/
def bothStep (B : ℕ) : Prog 42 :=
  .ifBlank 3 (Prog.nop 3) (.ifBlank 4 (Prog.nop 4)
    (rdN 6 3 5 B ⨾ rdN 6 4 5 B ⨾ .prim (.clear 6)))

def both (B : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 3
  | m+1 => bothStep B ⨾ both B m

def stash (s : Store 42) (xs ys : List (List Bool)) : Store 42 :=
  Function.update (Function.update s 3 (encodeTuple xs)) 4 (encodeTuple ys)

theorem run_both (B m : ℕ) (s : Store 42) (xs ys : List (List Bool))
    (hl : min xs.length ys.length ≤ m) (h5 : s 5 = []) (h6 : s 6 = [])
    (hx : ∀ w ∈ xs, w.length < B) (hy : ∀ w ∈ ys, w.length < B) :
    run (both B m) (stash s xs ys) =
      stash s (xs.drop ys.length) (ys.drop xs.length) := by
  induction m generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp_all [both]
  | succ m ih =>
    rw [both,run_seq]
    cases xs with
    | nil =>
      simp [bothStep,run_ifBlank,stash,encodeTuple_nil,Function.update_apply]
      simpa [stash,Function.update_apply,encodeTuple_nil] using ih [] ys (by simp) (by simp) hy
    | cons x xs =>
      cases ys with
      | nil =>
        have idle : run (bothStep B) (stash s (x::xs) []) = stash s (x::xs) [] := by
          simp [bothStep,run_ifBlank,stash,encodeTuple_cons,encodeTuple_nil,MultiTapeTM.frame]
        rw [idle,ih _ [] (by simp) hx (by simp)]
      | cons y ys =>
        have step : run (bothStep B) (stash s (x::xs) (y::ys)) = stash s xs ys := by
          have sx : (stash s (x::xs) (y::ys)) 3 ≠ [] := by
            simp [stash,encodeTuple_cons,MultiTapeTM.frame]
          have sy : (stash s (x::xs) (y::ys)) 4 ≠ [] := by
            simp [stash,encodeTuple_cons,MultiTapeTM.frame]
          rw [bothStep,run_ifBlank,if_neg sx,run_ifBlank,if_neg sy,run_seq,
            run_rdN (by decide) (by decide) (by decide) x (encodeTuple xs) B _
              (by simp [stash,encodeTuple_cons]) (by simp [stash,h5]) (hx _ (by simp)),run_seq,
            run_rdN (by decide) (by decide) (by decide) y (encodeTuple ys) B _
              (by simp [stash,encodeTuple_cons]) (by simp [stash,h5]) (hy _ (by simp)),run_prim]
          funext r
          by_cases a : r=6 <;> by_cases b : r=3 <;> by_cases c : r=4 <;>
            simp_all [stash,Prim.apply,Function.update_apply]
        rw [step,ih xs ys (by simp at hl; omega) (fun w h => hx w (by simp [h]))
          (fun w h => hy w (by simp [h]))]
        rfl

def invert : ℕ → Prog 42
  | 0 => Prog.nop 7
  | k+1 => .ifBit 6 (.prim (.snoc 7 false)) (.prim (.snoc 7 true)) ⨾ .prim (.tail 6) ⨾ invert k

theorem run_invert (w : List Bool) (s : Store 42) (h : s 6 = w) :
    run (invert w.length) s = Function.update (Function.update s 6 []) 7 (s 7 ++ w.map not) := by
  induction w generalizing s with
  | nil => funext r; simp [invert,Function.update_apply]; split_ifs <;> simp_all
  | cons b w ih =>
    simp only [List.length_cons,invert,run_seq,run_ifBit,h,hd_cons]
    cases b <;> simp only [ite_false,ite_true,Bool.false_eq_true,run_prim]
    all_goals
      rw [ih _ (by simp [Prim.apply,h])]
      funext r
      by_cases hr : r = 7 <;> simp [Prim.apply,Function.update_apply,List.append_assoc,hr]

def readBlock (a : Fin 42) (n : ℕ) : Prog 42 := rdN 6 a 5 (n+1) ⨾ invert n

def block (n : ℕ) : Prog 42 := .ifBlank 3
  (.ifBlank 4 (NumberKit.emitW 7 (List.replicate n false)) (readBlock 4 n))
  (readBlock 3 n)

theorem run_from (a : Fin 42) (ha : a ≠ 5) (ha6 : 6 ≠ a) (ha7 : 7 ≠ a) (n : ℕ)
    (s : Store 42) (w r : List Bool) (he : s a = MultiTapeTM.frame w ++ r)
    (hl : w.length = n) (h5 : s 5 = []) (h6 : s 6 = []) :
    run (readBlock a n) s = Function.update (Function.update (Function.update s a r) 6 []) 7
      (s 7 ++ w.map not) := by
  rw [readBlock,run_seq,run_rdN ha6 (by decide) ha w r (n+1) s he h5 (by omega),← hl,
    run_invert w _ (by simp [ha6,h6])]
  funext v
  by_cases h : v = 7 <;> by_cases g : v = 6 <;> by_cases f : v = a <;>
    simp_all [Function.update_apply]

def withBlock (n m : ℕ) : Prog 42 :=
  .prim (.copy 3 1) ⨾ .prim (.copy 4 2) ⨾ both (n+1) m ⨾ block n

private theorem length_ok {xs : List (List Bool)} {n : ℕ}
    (h : ∀ w ∈ xs, w.length = n) : ∀ w ∈ xs, w.length < n+1 :=
  fun w hw => Nat.lt_succ_of_le (h w hw).le

theorem run_withBlock (n m : ℕ) (xs ys : List (List Bool)) (s : Store 42)
    (hm : min xs.length ys.length ≤ m) (hx : ∀ w ∈ xs, w.length = n)
    (hy : ∀ w ∈ ys, w.length = n) (h1 : s 1 = encodeTuple xs) (h2 : s 2 = encodeTuple ys)
    (h5 : s 5 = []) (h6 : s 6 = []) (h7 : s 7 = []) :
    run (withBlock n m) s 7 = extB n xs ys ∧
      ∀ a : Fin 42, a ≠ 3 → a ≠ 4 → a ≠ 6 → a ≠ 7 → run (withBlock n m) s a = s a := by
  have hcopy : Prim.apply (.copy 4 2) (Prim.apply (.copy 3 1) s) = stash s xs ys := by
    simp [stash,Prim.apply,h1,h2]
  simp only [withBlock,run_seq,run_prim,hcopy,run_both _ _ _ _ _ hm h5 h6 (length_ok hx) (length_ok hy)]
  unfold extB
  split
  · rename_i lt
    rw [List.drop_eq_nil_of_le lt.le,List.drop_eq_getElem_cons lt]
    rw [block,run_ifBlank,if_pos (by simp [stash,encodeTuple_nil]),run_ifBlank,
      if_neg (by simp only [stash,Function.update_apply]; norm_num; rw [List.drop_eq_getElem_cons lt,encodeTuple_cons]; simp [MultiTapeTM.frame]),run_from 4 (by decide) (by decide)
        (by decide) n _ (ys[xs.length]) (encodeTuple (ys.drop (xs.length+1)))
        (by simp only [stash,Function.update_apply]; norm_num; rw [List.drop_eq_getElem_cons lt,encodeTuple_cons]) (hy _ (List.getElem_mem _)) (by simp [stash,h5]) (by simp [stash,h6])]
    simp [stash,Function.update_apply,h7]; grind
  · rename_i hxy
    split
    · rename_i lt
      rw [List.drop_eq_nil_of_le lt.le,List.drop_eq_getElem_cons lt]
      rw [block,run_ifBlank,if_neg (by simp only [stash,Function.update_apply]; norm_num; rw [List.drop_eq_getElem_cons lt,encodeTuple_cons]; simp [MultiTapeTM.frame]),
        run_from 3 (by decide) (by decide) (by decide) n _ (xs[ys.length])
          (encodeTuple (xs.drop (ys.length+1))) (by simp only [stash,Function.update_apply]; norm_num; rw [List.drop_eq_getElem_cons lt,encodeTuple_cons])
          (hx _ (List.getElem_mem _)) (by simp [stash,h5]) (by simp [stash,h6])]
      simp [stash,Function.update_apply,h7]; grind
    · rename_i hyx
      rw [List.drop_eq_nil_of_le (by omega : xs.length ≤ ys.length),
        List.drop_eq_nil_of_le (by omega : ys.length ≤ xs.length)]
      rw [block,run_ifBlank,if_pos (by simp [stash,encodeTuple_nil]),run_ifBlank,
        if_pos (by simp [stash,encodeTuple_nil]),NumberKit.run_emitW]
      simp [stash,Function.update_apply,h7]; grind

def emitPair (n D : ℕ) : Prog 42 :=
  .prim (.copy 8 7) ⨾ frmN 1 7 n ⨾ frmN 2 8 n ⨾ frmL 41 D [1,2]

def prepP (n m D : ℕ) : Prog 42 := withBlock n m ⨾ emitPair n D

theorem run_prepP (n m D : ℕ) (xs ys : List (List Bool))
    (hm : min xs.length ys.length ≤ m) (hx : ∀ w ∈ xs, w.length = n)
    (hy : ∀ w ∈ ys, w.length = n)
    (hxD : (encodeTuple xs).length + (2*n+1) ≤ D) (hyD : (encodeTuple ys).length + (2*n+1) ≤ D) :
    let b := extB n xs ys
    run (prepP n m D) (ld [1,2] [encodeTuple xs,encodeTuple ys]) 41 =
      encodeTuple [encodeTuple (xs ++ [b]),encodeTuple (ys ++ [b])] := by
  let s := ld ([1,2] : List (Fin 42)) [encodeTuple xs,encodeTuple ys]
  let u := run (withBlock n m) s
  obtain ⟨h7,hr⟩ := run_withBlock n m xs ys s hm hx hy rfl rfl rfl rfl rfl
  change u 7 = _ at h7
  have h1 : u 1 = encodeTuple xs := hr 1 (by decide) (by decide) (by decide) (by decide)
  have h2 : u 2 = encodeTuple ys := hr 2 (by decide) (by decide) (by decide) (by decide)
  have h41 : u 41 = [] := hr 41 (by decide) (by decide) (by decide) (by decide)
  let b := extB n xs ys
  have hb : b.length = n := extB_length hx hy
  change run (emitPair n D) u 41 = _
  rw [emitPair,run_seq,run_prim,run_seq,run_frmN (by decide) n _ (by simp [Prim.apply,h7,hb,extB_length hx hy]),
    run_seq,run_frmN (by decide) n _ (by simp [Prim.apply,h7,extB_length hx hy])]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro a (rfl|rfl) <;> simp [Prim.apply,h1,h2,h7,length_frame,extB_length hx hy] <;> omega)]
  simp [Prim.apply,h1,h2,h7,h41,GGMHM.encodeTuple_append',encodeTuple_single]

theorem lf_both (B : ℕ) : ∀ m, (both B m).LoopFree
  | 0 => trivial
  | m+1 => ⟨⟨trivial,trivial,lf_rdN ..,lf_rdN ..,trivial⟩,lf_both B m⟩

theorem cf_both (B : ℕ) : ∀ m, (both B m).CoinFree
  | 0 => rfl
  | m+1 => by
    have h1 := cf_rdN (6 : Fin 42) 3 5 B
    have h2 := cf_rdN (6 : Fin 42) 4 5 B
    simp only [both,bothStep,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true] at *
    exact ⟨⟨rfl,rfl,h1,h2,trivial⟩,cf_both B m⟩

theorem lf_invert : ∀ n, (invert n).LoopFree
  | 0 => trivial
  | n+1 => ⟨⟨trivial,trivial⟩,trivial,lf_invert n⟩

theorem cf_invert : ∀ n, (invert n).CoinFree
  | 0 => rfl
  | n+1 => by
    simp only [invert,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true]
    exact ⟨⟨trivial,trivial⟩,trivial,cf_invert n⟩

theorem lf_prepP (n m D : ℕ) : (prepP n m D).LoopFree := by
  exact ⟨⟨trivial,trivial,lf_both ..,⟨⟨DHM.lf_emitW ..,lf_rdN ..,lf_invert _⟩,lf_rdN ..,lf_invert _⟩⟩,
    trivial,lf_frmN ..,lf_frmN ..,lf_frmL ..⟩

theorem cf_prepP (n m D : ℕ) : (prepP n m D).CoinFree := by
  have hb := cf_both (n+1) m
  have hi := cf_invert n
  have h3 := cf_rdN (6 : Fin 42) 3 5 (n+1)
  have h4 := cf_rdN (6 : Fin 42) 4 5 (n+1)
  have h1 := cf_frmN (1 : Fin 42) 7 n
  have h2 := cf_frmN (2 : Fin 42) 8 n
  have hf := cf_frmL (41 : Fin 42) D [1,2]
  have he := NumberKit.coinFree_emitW (7 : Fin 42) (List.replicate n false)
  simp only [prepP,withBlock,block,readBlock,emitPair,CoinFree,coinFreeB,Bool.and_eq_true] at *
  exact ⟨⟨trivial,trivial,hb,⟨he,h4,hi⟩,h3,hi⟩,trivial,h1,h2,hf⟩

theorem count_both (B : ℕ) : ∀ m, pcount (both B m) = m*(16*B+9)+1
  | 0 => by simp [both,Prog.nop,pcount]
  | m+1 => by simp [both,bothStep,Prog.nop,pcount,pcount_rdN,count_both B m]; ring

theorem count_invert : ∀ n, pcount (invert n) = 4*n+1
  | 0 => by simp [invert,Prog.nop,pcount]
  | n+1 => by simp [invert,Prog.nop,pcount,count_invert n]; ring

theorem count_prepP (n m D : ℕ) : pcount (prepP n m D) =
    m*(16*(n+1)+9)+35*n+10*D+38 := by
  simp [prepP,withBlock,emitPair,block,readBlock,pcount,count_both,count_invert,pcount_rdN,
    pcount_frmN,pcount_frmL,DHM.pcount_emitW]
  ring


def wordBound (n m : ℕ) := m*(2*n+1)

theorem length_query (n : ℕ) (xs : List (List Bool)) (hw : ∀ w ∈ xs, w.length = n) :
    (encodeTuple xs).length = xs.length*(2*n+1) := by
  induction xs with
  | nil => simp [encodeTuple_nil]
  | cons x xs ih =>
    rw [encodeTuple_cons,List.length_append,length_frame,hw _ (by simp),ih (fun v hv => hw v (by simp [hv]))]
    simp [Nat.add_mul,Nat.add_comm]

def width (n m : ℕ) := wordBound n m + (2*n+1)
def inputBound (n m : ℕ) := 4*wordBound n m+2

def checked (n m : ℕ) : Prog 42 :=
  .ifBlank 0 (Prog.nop 0) (parseP [1,2] (prepP n m (width n m)) (inputBound n m+1))

noncomputable def machine (n m : ℕ) : Machine := pM (checked n m) (inputBound n m)

theorem checked_lf (n m : ℕ) : (checked n m).LoopFree :=
  ⟨trivial,lf_parseP _ (lf_prepP ..) _⟩

theorem checked_cf (n m : ℕ) : (checked n m).CoinFree := by
  have hp := cf_prepP n m (width n m)
  have hr := cf_rdL (0 : Fin 42) 39 (inputBound n m+1) [1,2]
  simp only [checked,parseP,CoinFree,coinFreeB,Bool.and_eq_true] at *
  exact ⟨rfl,hr,hp⟩

theorem run_invalid (n m : ℕ) : (machine n m).run [] = PMF.pure [] := by
  rw [machine,run_pM _ (checked_lf ..) (checked_cf ..) _ _ (by simp)]
  simp [checked,run_ifBlank,inputStore]

theorem run_valid (n m : ℕ) (xs ys : List (List Bool)) (hx : xs.length ≤ m) (hy : ys.length ≤ m)
    (hxs : ∀ w ∈ xs, w.length = n) (hys : ∀ w ∈ ys, w.length = n) :
    (machine n m).run (encodeTuple [encodeTuple xs,encodeTuple ys]) =
      PMF.pure (encodeTuple [encodeTuple (xs ++ [extB n xs ys]),encodeTuple (ys ++ [extB n xs ys])]) := by
  let ws := [encodeTuple xs,encodeTuple ys]
  have lx : (encodeTuple xs).length ≤ wordBound n m := by rw [length_query n xs hxs]; exact Nat.mul_le_mul_right _ hx
  have ly : (encodeTuple ys).length ≤ wordBound n m := by rw [length_query n ys hys]; exact Nat.mul_le_mul_right _ hy
  have hb : (encodeTuple ws).length ≤ inputBound n m := by dsimp [ws,inputBound]; rw [PRFMAC.length_two]; omega
  rw [machine,run_pM _ (checked_lf ..) (checked_cf ..) _ _ hb,checked,run_ifBlank,
    if_neg (by simp [inputStore,ws,encodeTuple_cons,MultiTapeTM.frame])]
  have h := run_parseM [1,2] (by unfold Reserved; decide) (prepP n m (width n m))
    (lf_prepP ..) (cf_prepP ..) (inputBound n m+1) (inputBound n m) ws rfl
    (by dsimp [ws,inputBound]; simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro v (rfl|rfl) <;> omega) hb
  rw [parseM,run_pM _ (lf_parseP _ (lf_prepP ..) _) (EtMR.cf_seq2 (cf_rdL ..) (cf_prepP ..)) _ _ hb] at h
  apply h.trans
  dsimp only [ws,width]
  rw [run_prepP _ _ _ xs ys (le_trans (min_le_left ..) hx) hxs hys
    (Nat.add_le_add_right lx _) (Nat.add_le_add_right ly _)]

theorem cost_machine (n m : ℕ) : (machine n m).cost ≤ KM*(inputBound n m+
    (2+2*(8*(inputBound n m+1)+2)+1+(m*(16*(n+1)+9)+35*n+10*width n m+38))+1)^2 := by
  apply (cost_pM_le _ (checked_lf n m) _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [checked,Prog.nop,pcount,parseP,pcount_rdL,count_prepP]
  omega

end Foundations.NMAC.Separate
