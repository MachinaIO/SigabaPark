import Definitions.Def_Foundations_GlueP
import Definitions.Def_Foundations_Lamport_Machines

/-!
# Selecting Lamport signature entries on tape

A selector round reads a message bit and consumes two adjacent framed keys. It
copies the selected frame directly into the accumulating signature. Equal key
lengths make both branches advance the key tape by the same distance, including
when the keys are zero bits long.
-/

namespace Foundations.LamportSelect

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.ElGamalM Foundations.Lamport

theorem select_cons (x y : List Bool) (xs : List (List Bool)) (b : Bool) (bs : List Bool) :
    selectKeys (x :: y :: xs) (b :: bs) = (if b then y else x) :: selectKeys xs bs := by
  simp only [selectKeys, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
    List.getD_cons_zero]
  congr 1
  · cases b <;> rfl
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, List.getD_cons_succ]
    rw [show pos (i + 1) (bs.getD i false) = pos i (bs.getD i false) + 2 by unfold pos; omega]
    rfl

/-- Tape 1 holds the framed keys, tape 2 the message, and tape 8 the signature prefix. -/
def roundP (w : ℕ) : Prog 42 :=
  (.ifBit 2 (dropL 1 w ⨾ mvL 8 1 w) (mvL 8 1 w ⨾ dropL 1 w)) ⨾ .prim (.tail 2)

def rounds (n v : ℕ) : Prog 42 := rep 8 (roundP (2 * n + 1)) v

theorem round_lf (w : ℕ) : (roundP w).LoopFree :=
  ⟨⟨⟨lf_dropL .., lf_mvL ..⟩, ⟨lf_mvL .., lf_dropL ..⟩⟩, trivial⟩

theorem round_cf (w : ℕ) : (roundP w).CoinFree := by
  have h := cf_dropL (1 : Fin 42) w
  have h' := cf_mvL (8 : Fin 42) 1 w
  simp [roundP, Prog.CoinFree, Prog.coinFreeB] at h h' ⊢
  simp [h, h']

theorem count_rounds (n v : ℕ) : pcount (rounds n v) = v * (6 * (2 * n + 1) + 6) + 1 := by
  simp only [rounds, pcount_rep, roundP, pcount, pcount_mvL, pcount_dropL]
  ring

theorem run_round (w : ℕ) (a b rest msg : List Bool) (bit : Bool) (s : Store 42)
    (ha : a.length = w) (hb : b.length = w) (hk : s 1 = a ++ b ++ rest)
    (hm : s 2 = bit :: msg) :
    run (roundP w) s =
      Function.update (Function.update (Function.update s 8 (s 8 ++ (if bit then b else a)))
        1 rest) 2 msg := by
  have h1 : (a ++ (b ++ rest)).take w = a := by simp [← ha]
  have h2 : (a ++ (b ++ rest)).drop w = b ++ rest := by simp [← ha]
  have h3 : (b ++ rest).take w = b := by simp [← hb]
  have h4 : (b ++ rest).drop w = rest := by simp [← hb]
  cases bit <;>
    simp [roundP, run_ifBit, hm, hd, run_seq, run_mvL (by decide : (8 : Fin 42) ≠ 1),
      run_dropL, run_prim, Prim.apply, hk, List.append_assoc, h1, h2, h3, h4]
  funext i
  simp only [Function.update_apply]
  split_ifs <;> rfl

theorem run_rounds (n : ℕ) (m : List Bool) (xs : List (List Bool)) (s : Store 42)
    (hl : xs.length = 2 * m.length) (hw : ∀ x ∈ xs, x.length = n)
    (hk : s 1 = encodeTuple xs) (hm : s 2 = m) :
    run (rounds n m.length) s =
      Function.update (Function.update (Function.update s 8 (s 8 ++ encodeTuple (selectKeys xs m)))
        1 []) 2 [] := by
  induction m generalizing xs s with
  | nil =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst xs
    simp only [rounds, List.length_nil, rep, run_nop]
    funext i
    simp only [encodeTuple_nil] at hk
    by_cases h2 : i = 2 <;> by_cases h1 : i = 1 <;> by_cases h8 : i = 8 <;>
      simp [selectKeys, encodeTuple_nil, h1, h2, h8, hm, hk]
  | cons b bs ih =>
    obtain _ | ⟨x, xs⟩ := xs
    · simp at hl
    obtain _ | ⟨y, xs⟩ := xs
    · simp at hl; omega
    have hx := hw x (by simp)
    have hy := hw y (by simp)
    have hr := run_round (2 * n + 1) (MultiTapeTM.frame x) (MultiTapeTM.frame y)
      (encodeTuple xs) bs b s (by rw [length_frame, hx]) (by rw [length_frame, hy])
      (by simpa [encodeTuple_cons, List.append_assoc] using hk) hm
    simp only [rounds, List.length_cons, rep, run_seq]
    rw [hr, show rep 8 (roundP (2 * n + 1)) bs.length = rounds n bs.length by rfl]
    rw [ih xs _ (by simp at hl; omega) (fun z hz => hw z (by simp [hz])) (by simp) (by simp)]
    rw [select_cons, encodeTuple_cons]
    funext i
    cases b <;> simp [Function.update_apply, List.append_assoc] <;> split_ifs <;> rfl

/-- The signing machine parses the primitive input and frames its single output. -/
def core (n v : ℕ) : Prog 42 := rounds n v ⨾ frmN 41 8 (v * (2*n+1))

theorem core_lf (n v : ℕ) : (core n v).LoopFree :=
  ⟨lf_rep _ (round_lf _) _, lf_frmN ..⟩

theorem core_cf (n v : ℕ) : (core n v).CoinFree := by
  have h := cf_rep (8 : Fin 42) (round_cf (2*n+1)) v
  have h' := cf_frmN (41 : Fin 42) 8 (v*(2*n+1))
  change ((rounds n v).coinFreeB && (frmN 41 8 (v*(2*n+1)) : Prog 42).coinFreeB) = true
  simp only [Prog.CoinFree] at h h'
  simp [rounds, h, h']

noncomputable def machine (p : Params) : Machine :=
  parseM [3,1,2] (core p.len p.msgLen) (signBound p + 1) (signBound p)

theorem cost_le (p : Params) :
    (machine p).cost ≤ GGMHM.KM *
      (signBound p + 3 * (8 * (signBound p + 1) + 2) +
        (p.msgLen * (6 * (2*p.len+1) + 6) + 1 + (5 * (p.msgLen*(2*p.len+1)) + 2)) + 2)^2 := by
  simpa [machine, core, pcount, count_rounds, pcount_frmN] using
    cost_parseM_le [3,1,2] (core_lf p.len p.msgLen) (signBound p + 1) (signBound p)

theorem sign_run (p : Params) (xs : List (List Bool)) (m : List Bool)
    (hl : xs.length = 2 * p.msgLen) (hw : ∀ x ∈ xs, x.length = p.len) (hm : m.length = p.msgLen) :
    (machine p).run (encodeTuple [sigPw p, encodeTuple xs, m]) =
      PMF.pure (encodeTuple [encodeTuple (selectKeys xs m)]) := by
  have hxs := Glue.length_encodeTuple_eq xs p.len hw
  rw [hl] at hxs
  have hs : ∀ x ∈ selectKeys xs m, x.length = p.len := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hp : pos i (m.getD i false) < xs.length := by
      have := List.mem_range.mp hi
      cases h : m.getD i false <;> simp [pos, hl] <;> omega
    rw [List.getD_eq_getElem _ _ hp]
    exact hw _ (List.getElem_mem ..)
  have hz := Glue.length_encodeTuple_eq _ p.len hs
  rw [show (selectKeys xs m).length = p.msgLen by simp [selectKeys, hm]] at hz
  rw [machine, run_parseM _ (by unfold Reserved; decide) _ (core_lf ..) (core_cf ..) _ _ _ rfl
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> unfold signBound <;> omega)
    (by rw [PRFMAC.length_three, signBound, hxs, hm])]
  let s := ld ([3,1,2] : List (Fin 42)) [sigPw p, encodeTuple xs, m]
  have hr := run_rounds p.len m xs s (by omega) hw (by simp [s, ld, updApp]) (by simp [s, ld, updApp])
  rw [hm] at hr
  simp only [core, run_seq]
  change PMF.pure (run (frmN 41 8 _) (run (rounds _ _) s) 41) = _
  rw [hr, run_frmN (by decide : (41 : Fin 42) ≠ 8) _ _ (by simp [s, ld, updApp, hz])]
  simp [s, ld, updApp, encodeTuple_single]

end Foundations.LamportSelect
