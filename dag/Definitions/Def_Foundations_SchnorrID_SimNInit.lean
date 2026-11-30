import Definitions.Def_Foundations_SchnorrID_SimNLay

/-!
# Schnorr identification: the preparation phase of the closed simulator

Support for `Foundations.SchnorrID.machSim_exists` (Boneh–Shoup v0.6, proof of Theorem 19.1).
**`init_runs`**: the closed simulator `SimN.simN` satisfies `InitRuns`
(`Def_Foundations_SchnorrID_SimNLay`): its first step stores the coin, then

* the core's digit-counter preparation `Compose.DigitPrep.dprepTM A.tapes Tc` (whose transitions
  ignore the coin, so its law-level run `runs_dprep` is a deterministic iterate `dIter`) writes
  `Tc + 1` cells `true` leftwards from `0` on the input mirror (`liftD`: a configuration of the
  preparation as one of `simN`, `stepB_liftD`, `dprep_path`);
* if `full`, the suffix phases write `false, false, frame y` further leftwards (`copy_path`), the
  input mirror being `mirT` of the word written so far (`mirT_snoc`);
* the rewind phase brings the mirror's head back to cell `0` (`rew_path`),

reaching the simulation of `A`'s initial state with the stored coin within `initT` steps.
-/

namespace Foundations
namespace SchnorrID
namespace SimN

open SigabaNeo Cslib Turing MultiTapeMachine StopSim Compose Compose.DigitPrep

variable {A : Machine 3} {ℓ Tc : ℕ} {full : Bool} {y : List Bool}

/-! ### The preparation as a deterministic iterate -/

/-- One step of the preparation. -/
def dstep (d : Config (A.tapes + 3) Bool (DState A.tapes Tc) (Fin 0) y) :
    Config (A.tapes + 3) Bool (DState A.tapes Tc) (Fin 0) y :=
  match d.tapes.state with
  | none => d
  | some q => d.step (dAct A.tapes Tc q d.tapes.workTapeSymbols) Fin.elim0 Fin.elim0

theorem law_one_dstep (d : Config (A.tapes + 3) Bool (DState A.tapes Tc) (Fin 0) y) :
    law (dprepTM A.tapes Tc) 1 d = PMF.pure (dstep d) := by
  rcases hs : d.tapes.state with _ | q
  · rw [law_halted _ _ _ hs]; simp [dstep, hs]
  · rw [law_one_det _ d hs (dAct A.tapes Tc q d.tapes.workTapeSymbols) Fin.elim0 Fin.elim0
      (fun _ => rfl)]
    simp [dstep, hs]

theorem law_iter (d : Config (A.tapes + 3) Bool (DState A.tapes Tc) (Fin 0) y) :
    ∀ n, law (dprepTM A.tapes Tc) n d = PMF.pure (dstep^[n] d) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [law_add, ih, PMF.pure_bind, law_one_dstep, Function.iterate_succ_apply']

theorem dprep_iter (y : List Bool) :
    (∀ i < dprepTime A.tapes Tc,
      (dstep^[i] ((dprepTM A.tapes Tc).initialConfig y)).tapes.state ≠ none) ∧
    dstep^[dprepTime A.tapes Tc] ((dprepTM A.tapes Tc).initialConfig y) =
      dFin (x := y) A.tapes Tc Tc := by
  obtain ⟨⟨hl, -⟩, hf⟩ := runs_dprep A.tapes Tc y
  refine ⟨fun i hi => hl i hi _ (by rw [law_iter]; simp), ?_⟩
  rw [law_iter] at hf
  have hm : dFin (x := y) A.tapes Tc Tc ∈
      (PMF.pure (dstep^[dprepTime A.tapes Tc] ((dprepTM A.tapes Tc).initialConfig y))).support := by
    rw [hf]; simp
  simp only [PMF.mem_support_pure_iff] at hm
  exact hm.symm

theorem dAct_fields (q : DState A.tapes Tc) (w : Fin (A.tapes + 3) → Option Bool) :
    (dAct A.tapes Tc q w).inputTape = 0 ∧ (dAct A.tapes Tc q w).output = none := by
  unfold dAct
  split <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩

/-! ### Lifting the preparation -/

/-- The tapes of a preparation configuration, extended with blank tapes. -/
def extF (G : Fin (A.tapes + 3) → ℤ → Option Bool) : Fin (nT A.tapes) → ℤ → Option Bool :=
  fun i => if h : i.val < A.tapes + 3 then G ⟨i.val, h⟩ else fun _ => none

/-- The heads of a preparation configuration, extended. -/
def extP (G : Fin (A.tapes + 3) → ℤ) : Fin (nT A.tapes) → ℤ :=
  fun i => if h : i.val < A.tapes + 3 then G ⟨i.val, h⟩ else 0

/-- A configuration of the preparation as one of `simN` (with the stored coin `b`). -/
def liftD (full : Bool) (b : Bool) (d : Config (A.tapes + 3) Bool (DState A.tapes Tc) (Fin 0) y) :
    Config (nT A.tapes) Bool (NS A ℓ Tc) Empty y :=
  ncfg (match d.tapes.state with
      | some q => some (sPrep b q)
      | none => some (sSuf b (if full then 0 else 7)))
    d.tapes.inputPos (extF d.tapes.workTapes) (extP d.tapes.workTapePos) d.tapes.output

theorem stepB_liftD (b b' : Bool) (d : Config (A.tapes + 3) Bool (DState A.tapes Tc) (Fin 0) y)
    (q : DState A.tapes Tc) (hq : d.tapes.state = some q) :
    stepB (simN A ℓ Tc full) b' (liftD full b d) = liftD (ℓ := ℓ) full b (dstep d) := by
  have hw : (fun i : Fin (A.tapes + 3) =>
      extF d.tapes.workTapes ⟨i.val, by have := i.isLt; simp only [nT]; omega⟩
        (extP d.tapes.workTapePos ⟨i.val, by have := i.isLt; simp only [nT]; omega⟩)) =
      d.tapes.workTapeSymbols := by
    funext i; simp [extF, extP, i.isLt, Cfg.workTapeSymbols]
  obtain ⟨h1, h2⟩ := dAct_fields q d.tapes.workTapeSymbols
  have hl : liftD (ℓ := ℓ) full b d = ncfg (some (sPrep b q)) d.tapes.inputPos
      (extF d.tapes.workTapes) (extP d.tapes.workTapePos) d.tapes.output := by
    simp [liftD, hq]
  rw [hl, stepB_ncfg _ b' (sPrep b q) _ _ _ _ 0
    (extW (dAct A.tapes Tc q d.tapes.workTapeSymbols).workTapes) none
    (some (match (dAct A.tapes Tc q d.tapes.workTapeSymbols).state with
      | some d' => sPrep b d'
      | none => sSuf b (if full then 0 else 7)))]
  · simp only [dstep, hq, liftD]
    unfold Config.step
    simp only [Turing.Action.apply, h1, h2, moveInputPos_zero, Option.toList_none,
      List.append_nil]
    congr 1
    · rcases (dAct A.tapes Tc q d.tapes.workTapeSymbols).state <;> rfl
    · funext i
      simp only [extF, extW]
      split_ifs with h
      · rcases ((dAct A.tapes Tc q d.tapes.workTapeSymbols).workTapes ⟨i.val, h⟩).1 <;>
          simp [Compose.upd, extP, h]
      · rfl
    · funext i
      simp only [extP, extW]
      split_ifs <;> simp
  · simp only [simN, sPrep, prepTr]
    rw [hw]
    rfl

/-! ### The start and the preparation as a path of `simN` -/

theorem extF_blank : extF (A := A) (fun _ _ => none) = fun _ _ => none := by
  funext i; simp only [extF]; split_ifs <;> rfl

theorem extP_zero : extP (A := A) (fun _ => 0) = fun _ => 0 := by
  funext i; simp only [extP]; split_ifs <;> rfl

theorem start_step (b : Bool) :
    stepB (simN A ℓ Tc full) b ((simN A ℓ Tc full).initialConfig y) =
      liftD full b ((dprepTM A.tapes Tc).initialConfig y) := by
  have hi : (simN A ℓ Tc full).initialConfig y =
      ncfg (some sStart) 1 (fun _ _ => none) (fun _ => 0) [] :=
    Config.ext rfl (funext fun e => e.elim)
  rw [hi, stepB_ncfg _ b sStart 1 _ _ [] 0 noW none (some (sPrep b (.inl 0))) rfl]
  simp only [liftD, MultiTapeMachine.initialConfig, Cfg.init, moveInputPos_zero, noW,
    Compose.upd, add_zero, List.append_nil, Option.toList_none]
  rw [extF_blank, extP_zero]
  rfl

theorem dprep_path (b : Bool) :
    DetPath (simN A ℓ Tc full) stopN (dprepTime A.tapes Tc)
      (liftD full b ((dprepTM A.tapes Tc).initialConfig y))
      (liftD full b (dFin (x := y) A.tapes Tc Tc)) := by
  obtain ⟨hl, hf⟩ := dprep_iter (A := A) (Tc := Tc) y
  rw [← hf]
  have h := detPath_chain (simN A ℓ Tc full) stopN
    (fun j => liftD (ℓ := ℓ) full b (dstep^[j] ((dprepTM A.tapes Tc).initialConfig y)))
    (dprepTime A.tapes Tc) (fun j hj => ?_)
  · simpa using h
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hl j hj)
  refine ⟨⟨sPrep b q, by simp [liftD, hq], rfl⟩, fun b' => ?_⟩
  rw [stepB_liftD b b' _ q hq, Function.iterate_succ_apply']

/-- The tapes during the suffix: the mirror `C`, the flag. -/
def Fof (C : ℤ → Option Bool) : Fin (nT A.tapes) → ℤ → Option Bool :=
  fun i => if i = tInp A.tapes then C else if i = tFlg A.tapes then Compose.flagTape
    else fun _ => none

theorem liftD_dFin (b : Bool) :
    liftD (ℓ := ℓ) full b (dFin (x := y) A.tapes Tc Tc) =
      ncfg (some (sSuf b (if full then 0 else 7))) 1 (Fof (A := A) (clkW (Tc + 1)))
        (Function.update (fun _ => 0) (tInp A.tapes) (1 - (Tc : ℤ))) [] := by
  simp only [liftD, dFin, gc]
  congr 1
  · funext i
    simp only [extF, Fof, dF, tInp, tFlg, Fin.ext_iff]
    split_ifs <;> first | rfl | omega | simp
  · funext i
    by_cases h : i = tInp A.tapes
    · subst h; simp [extP, dP, tInp]
    · rw [Function.update_of_ne h]
      have h' : i.val ≠ A.tapes + 1 := fun e => h (Fin.ext e)
      simp only [extP, dP]
      split_ifs <;> first | rfl | omega

/-! ### The suffix and the rewind -/

theorem suf_step (b b' : Bool) (j : Fin 8) (ip : Fin (y.length + 2)) (C : ℤ → Option Bool)
    (p : ℤ) (m : SignType) (sw : Option (Option Bool)) (d : SignType) (q' : Option (NS A ℓ Tc))
    (h : ∀ w : Fin (nT A.tapes) → Option Bool, w (tInp A.tapes) = C p →
      sufTr b j ((ncfg (k := nT A.tapes) (some (sSuf (A := A) (ℓ := ℓ) (Tc := Tc) b j)) ip
        (Fof C) (Function.update (fun _ => 0) (tInp A.tapes) p) []).tapes.inputSymbol) w =
        insS m (onT (tInp A.tapes) sw d) none q') :
    stepB (simN A ℓ Tc full) b' (ncfg (some (sSuf b j)) ip (Fof C)
        (Function.update (fun _ => 0) (tInp A.tapes) p) []) =
      ncfg q' (moveInputPos ip m) (Fof (Compose.upd C p sw))
        (Function.update (fun _ => 0) (tInp A.tapes) (p + d)) [] := by
  rw [stepB_ncfg _ b' _ ip _ _ [] m (onT (tInp A.tapes) sw d) none q', onT_F, onT_P]
  · simp only [List.append_nil, Option.toList_none, Function.update_self,
      Function.update_idem]
    congr 1
    funext i
    by_cases hi : i = tInp A.tapes
    · subst hi; simp [Fof]
    · rw [Function.update_of_ne hi]; simp [Fof, hi]
  · simp only [simN, sSuf]
    exact h _ (by simp [Fof])

theorem mirT_snoc (L : List Bool) (v : Bool) :
    Compose.upd (mirT L) (-(L.length : ℤ)) (some (some v)) = mirT (L ++ [v]) := by
  funext z
  simp only [Compose.upd, mirT, Function.update]
  by_cases hz : z = -(L.length : ℤ)
  · subst hz; simp
  · rw [dif_neg hz]
    split_ifs with h1
    · have hne : (-z).toNat ≠ L.length := by omega
      rcases lt_or_gt_of_ne hne with hn | hn
      · rw [List.getElem?_append_left hn]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    · rfl

theorem rew_path (b : Bool) (L : List Bool) :
    ∀ r, r ≤ L.length → ∀ ip : Fin (y.length + 2),
      DetPath (simN A ℓ Tc full) stopN (r + 1)
        (ncfg (some (sSuf b 7)) ip (Fof (A := A) (mirT L))
          (Function.update (fun _ => 0) (tInp A.tapes) (1 - (r : ℤ))) [])
        (ncfg (some (sSim A.machine.initial false (false, false) (some b))) ip (Fof (mirT L))
          (fun _ => 0) []) := by
  intro r
  induction r with
  | zero =>
    intro _ ip
    refine detPath_succ _ _ 0 _ _ _ (sSuf b 7) rfl rfl (fun b' => ?_) rfl
    rw [suf_step b b' 7 ip _ _ 0 none (-1) _ (fun w hw => ?_)]
    · simp only [Compose.upd, moveInputPos_zero]
      congr 1
      funext i; by_cases hi : i = tInp A.tapes
      · subst hi; simp
      · simp [hi]
    · have h1 : mirT L ((1 : ℤ) - ((0 : ℕ) : ℤ)) = none := by simp [mirT]
      simp only [sufTr]
      rw [if_pos (by rw [hw, h1])]
      rfl
  | succ r ih =>
    intro hr ip
    refine detPath_succ _ _ _ _ (ncfg (some (sSuf b 7)) ip (Fof (mirT L))
        (Function.update (fun _ => 0) (tInp A.tapes) (1 - (r : ℤ))) []) _ (sSuf b 7) rfl rfl
        (fun b' => ?_) (ih (by omega) ip)
    · rw [suf_step b b' 7 ip _ _ 0 none 1 _ (fun w hw => ?_)]
      · simp only [Compose.upd, moveInputPos_zero]
        congr 2
        push_cast
        rw [show ((1 : SignType) : ℤ) = 1 from rfl]; ring
      · have h1 : mirT L ((1 : ℤ) - ((r + 1 : ℕ) : ℤ)) ≠ none := by
          simp only [mirT]
          rw [if_pos (by push_cast; omega)]
          rw [show (-((1 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat = r by push_cast; omega]
          simp only [ne_eq, List.getElem?_eq_none_iff, not_le]; omega
        simp only [sufTr]
        rw [if_neg (by rw [hw]; exact h1)]
        rfl

/-- The mirror word after copying `i` bits of `y`. -/
def Wc (y : List Bool) (Tc i : ℕ) : List Bool :=
  List.replicate (Tc + 1) true ++ [false, false] ++ (y.take i).flatMap (fun v => [true, v])

theorem Wc_succ (y : List Bool) (Tc i : ℕ) (hi : i < y.length) :
    Wc y Tc (i + 1) = Wc y Tc i ++ [true] ++ [y[i]] := by
  simp only [Wc, List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

theorem mirL_true (y : List Bool) (Tc : ℕ) : mirL y Tc true = Wc y Tc y.length ++ [false] := by
  simp [mirL, Wc, MultiTapeTM.frame]

theorem inputSym_in (s : Option (NS A ℓ Tc)) (i : ℕ) (hi : i < y.length) (h2 : i + 1 < y.length + 2)
    (F : Fin (nT A.tapes) → ℤ → Option Bool) (P : Fin (nT A.tapes) → ℤ) (out : List Bool) :
    (ncfg s ⟨i + 1, h2⟩ F P out).tapes.inputSymbol = some y[i] :=
  inputSymbolInner i (by show i + 1 = 1 + i; omega) hi

theorem inputSym_end (s : Option (NS A ℓ Tc)) (F : Fin (nT A.tapes) → ℤ → Option Bool)
    (P : Fin (nT A.tapes) → ℤ) (out : List Bool) :
    (ncfg (y := y) s ⟨y.length + 1, by omega⟩ F P out).tapes.inputSymbol = none :=
  inputSymbol_eq_none_of_boundary (Or.inr rfl)

theorem move_in (i : ℕ) (h2 : i + 1 < y.length + 2) (h3 : i + 2 < y.length + 2) :
    moveInputPos (⟨i + 1, h2⟩ : Fin (y.length + 2)) 1 = ⟨i + 2, h3⟩ := by
  exact moveInputPos_pos_of_ne_right _ (by show i + 1 ≠ y.length + 1; omega)

theorem copy_path (b : Bool) : ∀ n i, i + n = y.length → ∀ hi : i + 1 < y.length + 2,
    DetPath (simN A ℓ Tc full) stopN (2 * n + 1)
      (ncfg (some (sSuf b 4)) ⟨i + 1, hi⟩ (Fof (A := A) (mirT (Wc y Tc i)))
        (Function.update (fun _ => 0) (tInp A.tapes) (-((Wc y Tc i).length : ℤ))) [])
      (ncfg (some (sSuf b 7)) ⟨y.length + 1, by omega⟩ (Fof (mirT (Wc y Tc y.length ++ [false])))
        (Function.update (fun _ => 0) (tInp A.tapes) (-((Wc y Tc y.length).length : ℤ))) []) := by
  intro n
  induction n with
  | zero =>
    intro i hn hi
    obtain rfl : i = y.length := by omega
    refine detPath_succ _ _ 0 _ _ _ (sSuf b 4) rfl rfl (fun b' => ?_) rfl
    rw [suf_step b b' 4 _ _ _ 0 (some (some false)) 0 _ (fun w _ => ?_)]
    · simp only [moveInputPos_zero, mirT_snoc]
      congr 2
    · rw [inputSym_end]; rfl
  | succ n ih =>
    intro i hn hi
    have hiy : i < y.length := by omega
    have h3 : i + 2 < y.length + 2 := by omega
    refine detPath_succ _ _ _ _
      (ncfg (some (sSuf b (if y[i] then 6 else 5))) ⟨i + 1, hi⟩
        (Fof (A := A) (mirT (Wc y Tc i ++ [true])))
        (Function.update (fun _ => 0) (tInp A.tapes) (-((Wc y Tc i ++ [true]).length : ℤ))) [])
      _ (sSuf b 4) rfl rfl (fun b' => ?_) ?_
    · rw [suf_step b b' 4 _ _ _ 0 (some (some true)) (-1) _ (fun w _ => ?_)]
      · simp only [moveInputPos_zero, mirT_snoc]
        congr 2
        rw [show ((-1 : SignType) : ℤ) = -1 from rfl]; simp; ring
      · rw [inputSym_in _ i hiy]; rfl
    · rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring]
      refine detPath_succ _ _ _ _
        (ncfg (some (sSuf b 4)) ⟨i + 1 + 1, h3⟩ (Fof (A := A) (mirT (Wc y Tc (i + 1))))
          (Function.update (fun _ => 0) (tInp A.tapes) (-((Wc y Tc (i + 1)).length : ℤ))) [])
        _ _ rfl rfl (fun b' => ?_) (ih (i + 1) (by omega) h3)
      rw [suf_step b b' _ _ _ _ 1 (some (some y[i])) (-1) _ (fun w _ => ?_)]
      · rw [move_in i hi h3, mirT_snoc, ← Wc_succ y Tc i hiy]
        congr 2
        rw [show ((-1 : SignType) : ℤ) = -1 from rfl, Wc_succ y Tc i hiy]; simp; ring
      · cases y[i] <;> rfl

theorem clkW_eq (Tc : ℕ) : clkW (Tc + 1) = mirT (List.replicate (Tc + 1) true) := by
  funext z
  simp only [clkW, mirT, List.getElem?_replicate]
  split_ifs <;> first | rfl | omega

theorem flen (l : List Bool) : (l.flatMap fun v => [true, v]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.flatMap_cons, List.length_append, ih]; simp; ring

theorem len_mirL (y : List Bool) (Tc : ℕ) : (mirL y Tc true).length = Tc + 2 * y.length + 4 := by
  rw [mirL_true]; simp [Wc, flen]; ring

theorem Wc_zero (y : List Bool) (Tc : ℕ) :
    Wc y Tc 0 = List.replicate (Tc + 1) true ++ [false] ++ [false] := by
  simp [Wc]

theorem full_path (b : Bool) :
    DetPath (simN A ℓ Tc true) stopN (4 + (2 * y.length + 1) + ((mirL y Tc true).length + 1))
      (ncfg (some (sSuf b 0)) 1 (Fof (A := A) (mirT (List.replicate (Tc + 1) true)))
        (Function.update (fun _ => 0) (tInp A.tapes) (1 - (Tc : ℤ))) [])
      (ncfg (y := y) (some (sSim A.machine.initial false (false, false) (some b)))
        ⟨y.length + 1, by omega⟩ (Fof (mirT (mirL y Tc true))) (fun _ => 0) []) := by
  set R := List.replicate (Tc + 1) true with hR
  have hRl : (R.length : ℤ) = Tc + 1 := by simp [hR]
  have h4 : DetPath (simN A ℓ Tc true) stopN 4
      (ncfg (y := y) (some (sSuf b 0)) 1 (Fof (A := A) (mirT R))
        (Function.update (fun _ => 0) (tInp A.tapes) (1 - (Tc : ℤ))) [])
      (ncfg (some (sSuf b 4)) ⟨0 + 1, by omega⟩ (Fof (A := A) (mirT (Wc y Tc 0)))
        (Function.update (fun _ => 0) (tInp A.tapes) (-((Wc y Tc 0).length : ℤ))) []) := by
    refine detPath_succ _ _ _ _ (ncfg (y := y) (some (sSuf b 1)) 1 (Fof (A := A) (mirT R))
        (Function.update (fun _ => 0) (tInp A.tapes) (-(Tc : ℤ))) []) _ (sSuf b 0) rfl rfl
        (fun b' => ?_) ?_
    · rw [suf_step b b' 0 _ _ _ 0 none (-1) _ (fun w _ => rfl)]
      simp only [moveInputPos_zero, Compose.upd]
      congr 2
      rw [show ((-1 : SignType) : ℤ) = -1 from rfl]; ring
    refine detPath_succ _ _ _ _ (ncfg (y := y) (some (sSuf b 2)) 1 (Fof (A := A) (mirT R))
        (Function.update (fun _ => 0) (tInp A.tapes) (-(R.length : ℤ))) []) _ (sSuf b 1) rfl rfl
        (fun b' => ?_) ?_
    · rw [suf_step b b' 1 _ _ _ 0 none (-1) _ (fun w _ => rfl)]
      simp only [moveInputPos_zero, Compose.upd]
      congr 2
      rw [show ((-1 : SignType) : ℤ) = -1 from rfl, hRl]; ring
    refine detPath_succ _ _ _ _ (ncfg (y := y) (some (sSuf b 3)) 1 (Fof (A := A) (mirT (R ++ [false])))
        (Function.update (fun _ => 0) (tInp A.tapes) (-((R ++ [false]).length : ℤ))) []) _
        (sSuf b 2) rfl rfl (fun b' => ?_) ?_
    · rw [suf_step b b' 2 _ _ _ 0 (some (some false)) (-1) _ (fun w _ => rfl)]
      simp only [moveInputPos_zero, mirT_snoc]
      congr 2
      rw [show ((-1 : SignType) : ℤ) = -1 from rfl]; simp; ring
    refine detPath_succ _ _ _ _ _ _ (sSuf b 3) rfl rfl (fun b' => ?_) rfl
    rw [suf_step b b' 3 _ _ _ 0 (some (some false)) (-1) _ (fun w _ => rfl)]
    simp only [moveInputPos_zero, mirT_snoc, Wc_zero]
    congr 2
    rw [show ((-1 : SignType) : ℤ) = -1 from rfl]; simp; rw [hRl]; ring
  have hc := copy_path (A := A) (ℓ := ℓ) (Tc := Tc) (full := true) (y := y) b y.length 0
    (by omega) (by omega)
  have e : (-((Wc y Tc y.length).length : ℤ)) = 1 - (((mirL y Tc true).length : ℕ) : ℤ) := by
    rw [mirL_true]; simp
  rw [← mirL_true, e] at hc
  have hr := rew_path (A := A) (ℓ := ℓ) (Tc := Tc) (full := true) (y := y) b (mirL y Tc true)
    (mirL y Tc true).length le_rfl ⟨y.length + 1, by omega⟩
  exact detPath_trans _ _ _ _ _ _ _ (detPath_trans _ _ _ _ _ _ _ h4 hc) hr

/-- **The preparation phase.** -/
theorem init_runs (A : Machine 3) (ℓ Tc : ℕ) (full : Bool) (y : List Bool) :
    InitRuns A ℓ Tc full y := by
  intro b
  have hd := dprep_path (A := A) (ℓ := ℓ) (Tc := Tc) (full := full) (y := y) b
  rw [liftD_dFin, clkW_eq] at hd
  rw [start_step]
  cases full with
  | false =>
    have hr := rew_path (A := A) (ℓ := ℓ) (Tc := Tc) (full := false) (y := y) b
      (List.replicate (Tc + 1) true) Tc (by simp) 1
    refine ⟨dprepTime A.tapes Tc + (Tc + 1), 1, by simp only [initT]; omega,
      detPath_trans _ _ _ _ _ _ _ hd hr⟩
  | true =>
    rw [if_pos rfl] at hd
    have hf := full_path (A := A) (ℓ := ℓ) (Tc := Tc) (y := y) b
    refine ⟨dprepTime A.tapes Tc + (4 + (2 * y.length + 1) + ((mirL y Tc true).length + 1)),
      ⟨y.length + 1, by omega⟩, ?_, detPath_trans _ _ _ _ _ _ _ hd hf⟩
    rw [len_mirL]; simp only [initT]; omega

end SimN
end SchnorrID
end Foundations
