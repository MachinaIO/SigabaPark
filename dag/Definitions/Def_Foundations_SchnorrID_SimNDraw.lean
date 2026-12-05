import Definitions.Def_Foundations_SchnorrID_SimNLay

/-!
# Schnorr identification: drawing the challenge and installing the attempt answer

Support for `Foundations.SchnorrID.machSim_exists` (Boneh–Shoup v0.6, proof of Theorem 19.1).
At the attempt the closed simulator `SimN.simN` is in the stopping state `sDraw nx sd 0`:

* `draw_coins`: `ℓ` steps on the coins `c` write `c` on the challenge tape `chl` (head at `ℓ`);
* `install_runs`: then `5ℓ + 7` coin-independent steps write the attempt answer
  `ansW c = false :: frame c` on `ans` (head at `0`), leaving `chl` with its head at `ℓ`, and
  reach the simulation state `sSim nx sd (true, true) none` (after the attempt, answer live).
-/

namespace Foundations
namespace SchnorrID
namespace SimN

open SigabaNeo Cslib Turing MultiTapeMachine StopSim

variable {A : Machine 3} {ℓ Tc : ℕ} {y : List Bool} (full : Bool)

/-- The coins: from `pre` written, `l` more coins finish the challenge. -/
theorem draw_coins (nx : Fin A.states) (sd : Bool) (ip : Fin (y.length + 2))
    (F : Fin (nT A.tapes) → ℤ → Option Bool) (P : Fin (nT A.tapes) → ℤ) (out : List Bool) :
    ∀ (l pre : List Bool) (h : pre.length + l.length = ℓ),
      (simN A ℓ Tc full).runClosedConfigFromCoins l
        (ncfg (some (sDraw nx sd ⟨pre.length, by omega⟩)) ip
          (Function.update F (tChl A.tapes) (tapeOfList pre))
          (Function.update P (tChl A.tapes) pre.length) out) =
      ncfg (some (sDraw nx sd ⟨ℓ, by omega⟩)) ip
          (Function.update F (tChl A.tapes) (tapeOfList (pre ++ l)))
          (Function.update P (tChl A.tapes) ℓ) out := by
  intro l
  induction l with
  | nil => intro pre h; simp only [List.length_nil, add_zero] at h; subst h; simp; rfl
  | cons v l ih =>
    intro pre h
    simp only [MultiTapePTM.runClosedConfigFromCoins, List.foldl_cons]
    have h1 : ((simN A ℓ Tc full).withCoin v).step
        (ncfg (some (sDraw nx sd ⟨pre.length, by simp at h; omega⟩)) ip
          (Function.update F (tChl A.tapes) (tapeOfList pre))
          (Function.update P (tChl A.tapes) pre.length) out) =
        ncfg (some (sDraw nx sd ⟨(pre ++ [v]).length, by simp at h ⊢; omega⟩)) ip
          (Function.update F (tChl A.tapes) (tapeOfList (pre ++ [v])))
          (Function.update P (tChl A.tapes) (pre ++ [v]).length) out := by
      have := stepB_ncfg (simN A ℓ Tc full) v (sDraw nx sd ⟨pre.length, by simp at h; omega⟩) ip
        (Function.update F (tChl A.tapes) (tapeOfList pre))
        (Function.update P (tChl A.tapes) pre.length) out 0
        (onT (tChl A.tapes) (some (some v)) 1) none
        (some (sDraw nx sd ⟨pre.length + 1, by simp at h; omega⟩)) (by
          show drawTr _ _ _ v = _
          unfold drawTr
          rw [dif_pos (show pre.length < ℓ by simp at h; omega)]
          rfl)
      unfold stepB at this
      rw [this, onT_F, onT_P]
      simp only [moveInputPos_zero, List.append_nil, Option.toList_none, Function.update_self,
        Function.update_idem, Compose.upd, tapeOfList_append_single, List.length_append,
        List.length_singleton, Nat.cast_add, Nat.cast_one]
      rfl
    rw [h1]
    have := ih (pre ++ [v]) (by simp at h ⊢; omega)
    simp only [List.append_assoc, List.singleton_append] at this
    exact this

/-! ### Writing the answer -/

/-- The tapes while writing: `chl` holds `cl` (head `j`), `ans` holds `false` and the pairs of the
first `j` bits (head at their end). -/
def wrF (F : Fin (nT A.tapes) → ℤ → Option Bool) (cl : List Bool) (j : ℕ) :
    Fin (nT A.tapes) → ℤ → Option Bool :=
  Function.update (Function.update F (tChl A.tapes) (tapeOfList cl)) (tAns A.tapes)
    (tapeOfList (false :: (cl.take j).flatMap fun b => [true, b]))

def wrP (P : Fin (nT A.tapes) → ℤ) (j : ℕ) (pa : ℤ) : Fin (nT A.tapes) → ℤ :=
  Function.update (Function.update P (tChl A.tapes) j) (tAns A.tapes) pa

theorem chl_ne_ans (kA : ℕ) : tChl kA ≠ tAns kA := by simp [tChl, tAns, Fin.ext_iff]

theorem tr_ph (j : Fin 23) (ob : Option Bool) (cx : Ctx A) (xN : Option Bool)
    (w : Fin (nT A.tapes) → Option Bool) (e : Empty → Option Bool) (b : Bool) :
    (simN A ℓ Tc full).tr (sPh j ob cx) xN w e b = phTr j ob cx w := rfl

theorem phTr5 (ob : Option Bool) (cx : Ctx A) (w : Fin (nT A.tapes) → Option Bool) :
    phTr (ℓ := ℓ) (Tc := Tc) 5 ob cx w = match w (tChl A.tapes) with
      | some v => ins 0 (on1 (tAns A.tapes) (some (some true)) 1) none (some (sPh 6 (some v) cx))
      | none => ins 0 (on1 (tAns A.tapes) (some (some false)) (-1)) none (some (sPh 7 none cx)) :=
  rfl

theorem phTr6 (ob : Option Bool) (cx : Ctx A) (w : Fin (nT A.tapes) → Option Bool) :
    phTr (ℓ := ℓ) (Tc := Tc) 6 ob cx w =
      ins 0 (on2 (tAns A.tapes) (some ob) 1 (tChl A.tapes) none 1) none (some (sPh 5 none cx)) :=
  rfl

theorem stop_ph (j : Fin 23) (ob : Option Bool) (cx : Ctx A) :
    (fun _ : NS A ℓ Tc => false) (sPh j ob cx) = false := rfl

/-- The rewind of `ans` (phase `7`): from the head at `p - 1` on a tape holding `l` (`p ≤ |l|`),
`p + 1` steps bring the head to `0` and resume the simulation with the answer live. -/
theorem ans_rewind (cx : Ctx A) (ip : Fin (y.length + 2)) (F : Fin (nT A.tapes) → ℤ → Option Bool)
    (P : Fin (nT A.tapes) → ℤ) (out l : List Bool) (hF : F (tAns A.tapes) = tapeOfList l) :
    ∀ p : ℕ, p ≤ l.length →
      DetPath (simN A ℓ Tc full) (fun _ => false) (p + 1)
        (ncfg (some (sPh 7 none cx)) ip F (Function.update P (tAns A.tapes) ((p : ℤ) - 1)) out)
        (ncfg (some (sSim cx.1 cx.2.1 (true, true) none)) ip F
          (Function.update P (tAns A.tapes) 0) out) := by
  intro p
  induction p with
  | zero =>
    intro _
    refine detPath_succ _ _ 0 _ _ _ _ rfl rfl (fun b => ?_) rfl
    rw [stepB_ncfg _ b _ ip F _ out 0 (onT (tAns A.tapes) none 1) none
      (some (sSim cx.1 cx.2.1 (true, true) none)), onT_F, onT_P]
    · simp [Compose.upd, moveInputPos_zero]
    · rw [tr_ph]
      have hm : tapeOfList l (-1) = none := (tapeOfList_eq_none_iff _ _).2 (Or.inl (by norm_num))
      simp [phTr, hF, hm]
      rfl
  | succ p ih =>
    intro hp
    refine detPath_succ _ _ _ _ _ _ _ rfl rfl (fun b => ?_) (ih (by omega))
    rw [stepB_ncfg _ b _ ip F _ out 0 (onT (tAns A.tapes) none (-1)) none
      (some (sPh 7 none cx)), onT_F, onT_P]
    · simp only [Compose.upd, Function.update_self, moveInputPos_zero, List.append_nil,
        Function.update_idem, Option.toList_none, Function.update_eq_self]
      congr 2
      rw [show ((-1 : SignType) : ℤ) = -1 from rfl]; push_cast; ring
    · rw [tr_ph]
      have hne : tapeOfList l ((p : ℤ) + 1 - 1) ≠ none := by
        rw [show ((p : ℤ) + 1 - 1) = (p : ℤ) by ring, Ne, tapeOfList_eq_none_iff]; omega
      simp only [phTr, Function.update_self, hF, Nat.cast_add, Nat.cast_one]
      rw [if_neg hne]
      rfl

theorem ansW_take (cl : List Bool) :
    ansW cl = (false :: (cl.take cl.length).flatMap fun b => [true, b]) ++ [false] := by
  simp [ansW, MultiTapeTM.frame]

theorem flatMap_take_succ (cl : List Bool) (j : ℕ) (hj : j < cl.length) :
    (cl.take (j + 1)).flatMap (fun b => [true, b]) =
      (cl.take j).flatMap (fun b => [true, b]) ++ [true, cl[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.flatMap_append]
  simp

theorem length_flatMap_take (cl : List Bool) (j : ℕ) (hj : j ≤ cl.length) :
    ((cl.take j).flatMap fun b => [true, b]).length = 2 * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [flatMap_take_succ cl j (by omega), List.length_append, ih (by omega)]
    simp; ring

/-- The loop writing the pairs, then the final `false` and the rewind of `ans`. -/
theorem write_loop (cx : Ctx A) (ip : Fin (y.length + 2)) (F : Fin (nT A.tapes) → ℤ → Option Bool)
    (P : Fin (nT A.tapes) → ℤ) (out cl : List Bool) :
    ∀ d j, j + d = cl.length →
      DetPath (simN A ℓ Tc full) (fun _ => false) (2 * d + 2 * cl.length + 3)
        (ncfg (some (sPh 5 none cx)) ip (wrF F cl j) (wrP P j (1 + 2 * j)) out)
        (ncfg (some (sSim cx.1 cx.2.1 (true, true) none)) ip
          (Function.update (Function.update F (tChl A.tapes) (tapeOfList cl)) (tAns A.tapes)
            (tapeOfList (ansW cl)))
          (wrP P cl.length 0) out) := by
  have hCA := chl_ne_ans A.tapes
  intro d
  induction d with
  | zero =>
    intro j hj
    simp only [add_zero] at hj
    subst hj
    -- the final `false`, then the rewind of `ans` from `2ℓ`
    have hl := ans_rewind (ℓ := ℓ) (Tc := Tc) full cx ip (Function.update (Function.update F (tChl A.tapes)
      (tapeOfList cl)) (tAns A.tapes) (tapeOfList (ansW cl))) (wrP P cl.length 0) out (ansW cl)
      (by simp) (2 * cl.length + 1) (by simp [ansW, MultiTapeTM.frame]; omega)
    simp only [wrP, Function.update_idem] at hl ⊢
    rw [show 2 * 0 + 2 * cl.length + 3 = (2 * cl.length + 1 + 1) + 1 by ring]
    refine detPath_succ _ _ _ _ _ _ _ rfl rfl (fun b => ?_) hl
    rw [stepB_ncfg _ b _ ip _ _ out 0 (onT (tAns A.tapes) (some (some false)) (-1)) none
      (some (sPh 7 none cx)), onT_F, onT_P]
    · simp only [moveInputPos_zero, List.append_nil, Option.toList_none, Compose.upd]
      congr 1
      · simp only [wrF, Function.update_self, Function.update_idem]
        congr 1
        rw [ansW_take, tapeOfList_append_single]
        congr 1
        simp only [List.length_cons, length_flatMap_take cl _ le_rfl]
        push_cast; ring
      · simp only [Function.update_self, Function.update_idem]
        congr 1
        rw [show ((-1 : SignType) : ℤ) = -1 from rfl]; push_cast; ring
    · rw [tr_ph]
      have hb : wrF F cl cl.length (tChl A.tapes) (wrP P cl.length (1 + 2 * cl.length)
          (tChl A.tapes)) = none := by
        simp only [wrF, wrP, Function.update_of_ne hCA, Function.update_self]
        exact (tapeOfList_eq_none_iff _ _).2 (Or.inr le_rfl)
      rw [phTr5]
      simp only [wrP] at hb
      rw [hb]
      rfl
  | succ d ih =>
    intro j hj
    have hjl : j < cl.length := by omega
    have hrd : wrF F cl j (tChl A.tapes) (wrP P j (1 + 2 * j) (tChl A.tapes)) = some cl[j] := by
      simp only [wrF, wrP, Function.update_of_ne hCA, Function.update_self]
      simp [hjl]
    have h2 := ih (j + 1) (by omega)
    rw [show 2 * (d + 1) + 2 * cl.length + 3 = (2 * d + 2 * cl.length + 3) + 1 + 1 by ring]
    -- phase `5`: write `true`
    refine detPath_succ _ _ _ _ (ncfg (some (sPh 6 (some cl[j]) cx)) ip
      (Function.update (wrF F cl j) (tAns A.tapes)
        (tapeOfList ((false :: (cl.take j).flatMap fun b => [true, b]) ++ [true])))
      (Function.update (wrP P j (1 + 2 * j)) (tAns A.tapes) (2 + 2 * j)) out) _ _ rfl rfl
      (fun b => ?_) ?_
    · rw [stepB_ncfg _ b _ ip _ _ out 0 (onT (tAns A.tapes) (some (some true)) 1) none
        (some (sPh 6 (some cl[j]) cx)), onT_F, onT_P]
      · simp only [moveInputPos_zero, List.append_nil, Option.toList_none, Compose.upd]
        congr 1
        · congr 1
          simp only [wrF, wrP, Function.update_self]
          rw [tapeOfList_append_single]
          congr 1
          simp only [List.length_cons, length_flatMap_take cl _ hjl.le]
          push_cast; ring
        · congr 1
          simp only [wrP, Function.update_self]
          rw [show ((1 : SignType) : ℤ) = 1 from rfl]; ring
      · rw [tr_ph, phTr5, hrd]
        rfl
    -- phase `6`: write the bit, step `chl`
    refine detPath_succ _ _ _ _ _ _ _ rfl rfl (fun b => ?_) h2
    rw [stepB_ncfg _ b _ ip _ _ out 0
      (on2 (tAns A.tapes) (some (some cl[j])) 1 (tChl A.tapes) none 1) none (some (sPh 5 none cx))]
    · simp only [moveInputPos_zero, List.append_nil, Option.toList_none]
      congr 1
      · funext i
        by_cases hi : i = tAns A.tapes
        · subst hi
          simp only [on2, if_true, Compose.upd, wrF, wrP, Function.update_self]
          rw [flatMap_take_succ cl j hjl]
          set X := (cl.take j).flatMap fun b => [true, b] with hX
          rw [show (false :: (X ++ [true, cl[j]])) = ((false :: X) ++ [true]) ++ [cl[j]] by simp,
            tapeOfList_append_single ((false :: X) ++ [true]) cl[j]]
          congr 1
          simp only [hX, List.length_append, List.length_cons, length_flatMap_take cl _ hjl.le,
            List.length_singleton, List.length_nil]
          push_cast; ring
        · by_cases hc : i = tChl A.tapes
          · subst hc
            simp [on2, hi, Compose.upd, wrF, Function.update_of_ne hCA]
          · simp [on2, hi, hc, Compose.upd, wrF]
      · funext i
        by_cases hi : i = tAns A.tapes
        · subst hi
          simp only [on2, if_true, wrP, Function.update_self]
          rw [show ((1 : SignType) : ℤ) = 1 from rfl]; push_cast; ring
        · by_cases hc : i = tChl A.tapes
          · subst hc
            simp [on2, hi, wrP, Function.update_of_ne hCA]
          · simp [on2, hi, hc, wrP]
    · rw [tr_ph, phTr6]
      rfl

/-- **Drawing and installing**: from the stopping state `sDraw nx sd 0` with `chl` and `ans` blank
at `0`, `ℓ` steps on the coins `c` and `5ℓ + 7` coin-independent steps write `c` on `chl` (head at
`ℓ`) and `ansW c` on `ans` (head at `0`) and resume the simulation after the attempt. -/
theorem install_runs (nx : Fin A.states) (sd : Bool) (ip : Fin (y.length + 2))
    (F : Fin (nT A.tapes) → ℤ → Option Bool) (P : Fin (nT A.tapes) → ℤ) (out : List Bool)
    (hFc : F (tChl A.tapes) = fun _ => none) (hPc : P (tChl A.tapes) = 0)
    (hFa : F (tAns A.tapes) = fun _ => none) (hPa : P (tAns A.tapes) = 0) (c : Chal ℓ) :
    DetPath (simN A ℓ Tc full) (fun _ => false) (5 * ℓ + 7)
      ((simN A ℓ Tc full).runClosedConfigFromCoins (List.ofFn c)
        (ncfg (some (sDraw nx sd 0)) ip F P out))
      (ncfg (some (sSim nx sd (true, true) none)) ip
        (Function.update (Function.update F (tChl A.tapes) (tapeOfList (List.ofFn c)))
          (tAns A.tapes) (tapeOfList (ansW (List.ofFn c))))
        (Function.update (Function.update P (tChl A.tapes) ℓ) (tAns A.tapes) 0) out) := by
  have hCA := chl_ne_ans A.tapes
  set cl := List.ofFn c with hcl
  have hlen : cl.length = ℓ := List.length_ofFn
  -- the coins
  have hc := draw_coins (ℓ := ℓ) (Tc := Tc) full nx sd ip F P out cl [] (by simp [hlen])
  simp only [List.nil_append, List.length_nil, Nat.cast_zero, tapeOfList_nil] at hc
  rw [show (⟨0, by omega⟩ : Fin (ℓ + 1)) = 0 from rfl, ← hFc, Function.update_eq_self,
    ← hPc, Function.update_eq_self] at hc
  rw [hc]
  -- the step out of the drawing states
  rw [show 5 * ℓ + 7 = ((cl.length + 2) + ((2 * cl.length + 2 * cl.length + 3) + 1)) + 1 by
    rw [hlen]; ring]
  refine detPath_succ _ _ _ _ (ncfg (some (sPh 2 none (nx, sd, (true, true)))) ip
    (Function.update F (tChl A.tapes) (tapeOfList cl))
    (Function.update P (tChl A.tapes) ℓ) out) _ _ rfl rfl (fun b => ?_) ?_
  · rw [stepB_ncfg _ b _ ip _ _ out 0 noW none (some (sPh 2 none (nx, sd, (true, true))))]
    · simp [noW, Compose.upd, moveInputPos_zero]
    · show drawTr _ _ _ b = _
      unfold drawTr
      rw [dif_neg (by simp)]
      rfl
  -- rewind `chl`
  refine detPath_trans _ _ _ _ _ (ncfg (some (sPh 4 none (nx, sd, (true, true)))) ip
    (Function.update F (tChl A.tapes) (tapeOfList cl))
    (Function.update (Function.update P (tChl A.tapes) ℓ) (tChl A.tapes) 0) out) _
    (rewind_runs _ _ (tChl A.tapes) (sPh 2 none (nx, sd, (true, true)))
      (sPh 3 none (nx, sd, (true, true))) (sPh 4 none (nx, sd, (true, true))) rfl rfl
      (fun _ _ _ => rfl) (fun _ w _ => by rw [tr_ph]; rfl) ip _ _ out cl (by simp) cl.length le_rfl
      (by simp [hlen])) ?_
  -- write `false` on `ans`
  refine detPath_succ _ _ _ _ (ncfg (some (sPh 5 none (nx, sd, (true, true)))) ip
    (wrF F cl 0) (wrP P 0 (1 + 2 * (0 : ℕ))) out) _ _ rfl rfl (fun b => ?_) ?_
  · rw [stepB_ncfg _ b _ ip _ _ out 0 (onT (tAns A.tapes) (some (some false)) 1) none
      (some (sPh 5 none (nx, sd, (true, true)))) (by rw [tr_ph]; rfl), onT_F, onT_P]
    simp only [moveInputPos_zero, List.append_nil, Option.toList_none, Compose.upd]
    congr 1
    · simp only [wrF, Function.update_of_ne hCA.symm, hFa, List.take_zero, List.flatMap_nil]
      congr 1
      rw [hPa, show ([false] : List Bool) = [] ++ [false] from rfl, tapeOfList_append_single]
      simp
    · simp only [wrP, Function.update_of_ne hCA.symm, hPa, Function.update_idem]
      congr 1
  · have hw := write_loop (ℓ := ℓ) (Tc := Tc) full (nx, sd, (true, true)) ip F P out cl cl.length 0
      (by simp)
    simp only [wrP] at hw ⊢
    rw [hlen] at hw ⊢
    exact hw

end SimN
end SchnorrID
end Foundations
