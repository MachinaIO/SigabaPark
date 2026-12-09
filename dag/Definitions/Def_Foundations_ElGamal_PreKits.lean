import Definitions.Def_Foundations_ElGamal_Machines
import Definitions.Def_Foundations_ElGamal_Reduction

/-!
# The preparation machines of the ElGamal DDH and KDF wrappers

Boneh–Shoup (v0.6), Section 11.5.2 (p. 448–451), proof of Theorem 11.5. The DDH and KDF wrappers
of `Def_Foundations_ElGamal_Reduction` start with a preparation machine that turns their own
challenge into the initial state word `encSt (view (g^α), some (g^β, k))` of the closed challenger
(`PreDDHKit`, `PreKDFKit`). This file builds both machines with the 42-tape bounded-loader stages
of `Def_Foundations_Schnorr_Machines` (`SchnorrM.machB`) and the arithmetic programs of
`Def_Foundations_ElGamal_Machines`:

* **`B_kdf`'s preparation** (`machQ`, one stage, `t` coins): on `encodeTuple [pwK, g^β, z]` it
  skips `pwK`, reads `g^β` (`rd`), computes `α := R mod q` and `g^α` (`coreA`), and outputs
  `encodeTuple [encodeTuple [pwE, g^α], g^β, z]` (`out_Q`). Law: `run_machQ`; kit: `preKDFKit`.
* **`B_ddh`'s preparation** (`machD = D1 ⨟ ⟨H⟩ ⨟ D3`, no coins): `D1` splits the raw input
  `g^α ++ g^β ++ g^γ` (fixed width) and outputs
  `frame (encodeTuple [pwK, g^β, g^γ]) ++ frame (encodeTuple [pwE, g^α]) ++ frame g^β`
  (`out_D1`); `⟨H⟩ = Carry.onFirst` runs the KDF's machine on the first frame; `D3` reads the
  KDF's output `wh` (`setupZ`) and outputs `encodeTuple [view g^α, g^β, dec1 wh]` (`out_D3`).
  Law: `run_machD` (and `KDF.eval = (run …).map dec1`, `Glue.out1_eq_map`); kit: `preDDHKit`.

Main results: `preKDFKit` (cost `≤ KM · X^4`, `cost_machQ`), `preDDHKit` (cost `≤ KD · X^10`,
`cost_machD`), `preKDFKit_exists'`, `preDDHKit_exists'` (the statements of the theorem nodes
`Foundations.ElGamalR.preKDFKit_exists` and `preDDHKit_exists`).
-/

set_option linter.unusedSimpArgs false

namespace Foundations.ElGamalP

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM Foundations.ElGamalM.ElG
open NumberKit SchnorrM SchnorrM.SchnorrImpl DHM
open scoped ENNReal

/-! ### The KDF wrapper's preparation -/

section Q

variable (P : DLog.ZpParams) (p : PKE.Params) (secK zLen : ℕ)

/-- Skip `frame pwK`, `11 := g^β ++ 0`; the input left on tape `0` is `frame z`. -/
def setupQ : Prog 42 :=
  setupC P ⨾ dropN 0 (2 * (pwK P secK zLen).length + 1) ⨾ rd 11 P.width [false]

/-- The length of `frame pwE ++ frame g^α`. -/
def LV : ℕ := 2 * (pwE p).length + 1 + (2 * P.width + 1)

/-- Output `frame (frame pwE ++ frame g^α) ++ frame g^β ++ frame z` (`frame z` at most `N` bits). -/
def postQ (N : ℕ) : Prog 42 :=
  emitW 20 (MultiTapeTM.frame (pwE p)) ⨾ outG 20 13 P.width ⨾ outG 1 20 (LV P p) ⨾
    outG 1 11 P.width ⨾ moveN 1 0 N

variable {P}

theorem setup_Q (β : ℕ) (z u : List Bool) :
    let s := run (setupQ P secK zLen)
      (Function.update (inputStore 0 (encodeTuple [pwK P secK zLen, P.elt β, z])) 2 u)
    Blank19 s ∧ Consts P s ∧ s 0 = MultiTapeTM.frame z ∧ s 1 = [] ∧ s 2 = u ∧
      s 11 = P.elt β ++ [false] := by
  intro s
  simp only [s, setupQ, run_seq]
  have hI := init_setupC P (encodeTuple [pwK P secK zLen, P.elt β, z]) u
  set s1 := run (setupC P)
    (Function.update (inputStore 0 (encodeTuple [pwK P secK zLen, P.elt β, z])) 2 u)
  have b11 := hI.blank 11 (by decide)
  rw [run_skip s1 (pwK P secK zLen) _ (by rw [hI.t0, frame_append]) _ (by rw [Prog.length_frame])]
  rw [run_rd (o := 11) (by decide) _ (P.elt β) (encodeTuple [z]) _ (by simp [frame_append]) _
    (length_elt β)]
  have hB := hI.blank19
  have hCs := hI.consts
  refine ⟨?_, ?_, by simp [Prog.encodeTuple_single], by simp [hI.t1], by simp [hI.t2],
    by simp [b11]⟩
  · intro j hj
    have : j ≠ 0 := by rintro rfl; simp at hj
    have : j ≠ 11 := by rintro rfl; simp at hj
    simp [*, hB j hj]
  · constructor <;> simp [hCs.h3, hCs.h4, hCs.h5, hCs.h6, hCs.h7, hCs.h8, hCs.h9]

theorem run_postQ (N : ℕ) (t : Store 42) (V B M : List Bool) (h13 : t 13 = V) (h11 : t 11 = B)
    (h20 : t 20 = []) (h1 : t 1 = []) (h0 : t 0 = M) (hV : P.width ≤ V.length)
    (hB : P.width ≤ B.length) (hM : M.length ≤ N) :
    run (postQ P p N) t 1 =
      MultiTapeTM.frame (MultiTapeTM.frame (pwE p) ++ MultiTapeTM.frame (V.take P.width)) ++
        MultiTapeTM.frame (B.take P.width) ++ M := by
  simp only [postQ, run_seq]
  rw [run_emitW]
  set C := MultiTapeTM.frame (pwE p)
  set t2 := Function.update t 20 (t 20 ++ C) with ht2
  rw [run_outG (o := 20) (a := 13) (by decide) _ t2 (by simp [ht2, h13, hV])]
  set t3 := Function.update (Function.update t2 20
    (t2 20 ++ MultiTapeTM.frame ((t2 13).take P.width))) 13 ((t2 13).drop P.width) with ht3
  have e20 : t3 20 = C ++ MultiTapeTM.frame (V.take P.width) := by
    simp [ht3, ht2, h20, h13]
  have e1 : (t3 20).length = LV P p := by
    rw [e20]; simp [C, LV, Prog.length_frame, hV]
  rw [run_outG (o := 1) (a := 20) (by decide) _ t3 (by rw [e1])]
  set t4 := Function.update (Function.update t3 1 (t3 1 ++ MultiTapeTM.frame ((t3 20).take
    (LV P p)))) 20 ((t3 20).drop (LV P p)) with ht4
  have e11 : t4 11 = B := by simp [ht4, ht3, ht2, h11]
  rw [run_outG (o := 1) (a := 11) (by decide) _ t4 (by rw [e11]; exact hB)]
  set t5 := Function.update (Function.update t4 1 (t4 1 ++ MultiTapeTM.frame ((t4 11).take
    P.width))) 11 ((t4 11).drop P.width) with ht5
  rw [run_moveN (o := 1) (x := 0) (by decide) N t5]
  have e50 : t5 0 = M := by simp [ht5, ht4, ht3, ht2, h0]
  have e51 : t5 1 = MultiTapeTM.frame (C ++ MultiTapeTM.frame (V.take P.width)) ++
      MultiTapeTM.frame (B.take P.width) := by
    rw [ht5]
    simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 11 by decide), Function.update_self]
    rw [e11, ht4]
    simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 20 by decide), Function.update_self]
    rw [← e1, List.take_length, e20]
    simp [ht3, ht2, h1]
  simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 0 by decide), Function.update_self]
  rw [e51, e50, List.take_of_length_le hM]

/-- **The output of the KDF wrapper's preparation** after the coins `u`, `α = val u mod q`. -/
theorem out_Q (hv : P.Valid) (β : ℕ) (z u : List Bool) (N : ℕ)
    (hN : (MultiTapeTM.frame z).length ≤ N) :
    run (postQ P p N) (run coreA (run (setupQ P secK zLen)
      (Function.update (inputStore 0 (encodeTuple [pwK P secK zLen, P.elt β, z])) 2 u))) 1 =
      encodeTuple [encodeTuple [pwE p, P.elt (val u % P.q)], P.elt β, z] := by
  obtain ⟨hB, hC, h0, h1, h2, h11⟩ := setup_Q secK zLen β z u
  set s := run (setupQ P secK zLen)
    (Function.update (inputStore 0 (encodeTuple [pwK P secK zLen, P.elt β, z])) 2 u)
  rw [run_coreA hv β s hB hC h11, h2]
  rw [run_postQ p N _ (toBits (DHImpl.W P) (P.g ^ (val u % P.q) % P.p)) (P.elt β ++ [false])
    (MultiTapeTM.frame z) (by simp) (by simp [h11]) (by simp [hB 20 (by decide)]) (by simp [h1])
    (by simp [h0]) (by simp [DHImpl.W]) (by simp [length_elt]) hN]
  simp [DHImpl.take_W, DHImpl.elt_eq, Prog.encodeTuple_cons, Prog.encodeTuple_nil, length_elt]

variable (P)

/-- The bound on `frame z`. -/
def NQ : ℕ := 2 * zLen + 1

/-- The bound on the input. -/
def nQ : ℕ := 2 * (pwK P secK zLen).length + 2 * P.width + 2 * zLen + 3

/-- **The KDF wrapper's preparation.** -/
noncomputable def machQ (t : ℕ) : Machine :=
  machB t (setupQ P secK zLen) coreA (postQ P p (NQ zLen)) (nQ P secK zLen)

def AQ (t : ℕ) : ℕ := 3 * t + 1 + pcount (setupQ P secK zLen)
def BQ (N : ℕ) : ℕ := pcount (postQ P p N)

theorem shapeQ (t N : ℕ) :
    Shape t (setupQ P secK zLen) coreA (postQ P p N) (AQ P secK zLen t) (BQ P p N) where
  lf_setup := ⟨lf_setupC P, lf_dropN' _, lf_rd _ _ _⟩
  cf_setup := cf_seq (cf_setupC P) (cf_seq (cf_dropN _) (cf_rd _ _ _))
  wf_setup := ⟨wf_setupC P, NumberKit.wf_dropN _ _, wf_rd _ _ _⟩
  ng_core := rfl
  wf_core := ⟨WF.map uZ_inj ModArith.wf_mulModP, WF.map uS1_inj ModArith.wf_powModP,
    WF.map uX_inj ModArith.wf_powModP⟩
  tbC_core := by
    simp only [coreA, tbC, Prog.tbC_map, ModArith.tbC_mulModP, ModArith.tbC_powModP]; omega
  tbD_core := by
    simp only [coreA, tbD, Prog.tbD_map, ModArith.tbD_mulModP, ModArith.tbD_powModP]; omega
  lf_post := ⟨lf_emitW' _ _, lf_outG _ _ _, lf_outG _ _ _, lf_outG _ _ _, lf_moveN _ _ _⟩
  cf_post := cf_seq (cf_emitW _ _) (cf_seq (cf_outG _ _ _) (cf_seq (cf_outG _ _ _) (cf_seq
    (cf_outG _ _ _) (NumberKit.coinFree_moveN _ _ _))))
  wf_post := wf_of_lf _ ⟨lf_emitW' _ _, lf_outG _ _ _, lf_outG _ _ _, lf_outG _ _ _,
    lf_moveN _ _ _⟩
  pc_pre := le_rfl
  pc_post := le_rfl

variable {P}

/-- **The law of the KDF wrapper's preparation.** -/
theorem run_machQ (hv : P.Valid) (t β : ℕ) (z : List Bool) (hz : z.length = zLen) :
    (machQ P p secK zLen t).run (encodeTuple [pwK P secK zLen, P.elt β, z]) =
      (NumberKit.expSampler P.q t).map fun α =>
        encodeTuple [encodeTuple [pwE p, P.elt α], P.elt β, z] := by
  have hx : (encodeTuple [pwK P secK zLen, P.elt β, z]).length ≤ nQ P secK zLen + 1 := by
    rw [len_tuple3, length_elt, hz]; unfold nQ; omega
  unfold machQ
  rw [run_machB (shapeQ P p secK zLen t (NQ zLen)) (nQ P secK zLen), List.take_of_length_le hx]
  have hA : ∀ u, run (postQ P p (NQ zLen)) (run coreA (run (setupQ P secK zLen)
      (Function.update (inputStore 0 (encodeTuple [pwK P secK zLen, P.elt β, z])) 2 u))) 1 =
      (fun α => encodeTuple [encodeTuple [pwE p, P.elt α], P.elt β, z]) (val u % P.q) :=
    fun u => out_Q p secK zLen hv β z u _ (by rw [Prog.length_frame, hz]; unfold NQ; omega)
  rw [show (fun u => run (postQ P p (NQ zLen)) (run coreA (run (setupQ P secK zLen)
      (Function.update (inputStore 0 (encodeTuple [pwK P secK zLen, P.elt β, z])) 2 u))) 1) =
      (fun u => (fun α => encodeTuple [encodeTuple [pwE p, P.elt α], P.elt β, z]) (val u % P.q))
      from funext hA]
  exact DHImpl.map_coins t P.q (fun α => encodeTuple [encodeTuple [pwE p, P.elt α], P.elt β, z])

end Q

/-! ### The DDH wrapper's preparation -/

section D

variable (P : DLog.ZpParams) (p : PKE.Params) (secK zLen : ℕ)

/-- On `g^α ++ g^β ++ g^γ`: `22 := frame g^α`, `23 := g^β ++ g^γ`, output
`frame (encodeTuple [pwK, g^β, g^γ]) ++ frame (encodeTuple [pwE, g^α]) ++ frame g^β`. -/
def postD1 : Prog 42 :=
  outG 22 0 P.width ⨾ .prim (.copy 23 0) ⨾ emitW 20 (MultiTapeTM.frame (pwK P secK zLen)) ⨾
    outG 20 0 P.width ⨾ outG 20 0 P.width ⨾ outG 1 20 (LH P secK zLen) ⨾
    emitW 24 (MultiTapeTM.frame (pwE p)) ⨾ moveN 24 22 (2 * P.width + 1) ⨾ outG 1 24 (LV P p) ⨾
    outG 1 23 P.width

variable {P}

theorem out_D1 (α β γ : ℕ) (u : List Bool) :
    run (postD1 P p secK zLen) (run coreT (run coreT
      (Function.update (inputStore 0 (P.elt α ++ P.elt β ++ P.elt γ)) 2 u))) 1 =
      MultiTapeTM.frame (encodeTuple [pwK P secK zLen, P.elt β, P.elt γ]) ++
        MultiTapeTM.frame (encodeTuple [pwE p, P.elt α]) ++ MultiTapeTM.frame (P.elt β) := by
  have la := length_elt (P := P) α
  have lb := length_elt (P := P) β
  have lc := length_elt (P := P) γ
  rw [coreT, run_nop, run_nop]
  set t0 := Function.update (inputStore (0 : Fin 42) (P.elt α ++ P.elt β ++ P.elt γ)) 2 u with ht0
  have z : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → t0 j = [] := by
    intro j h0 h2; simp [ht0, inputStore, h0, h2]
  have e0 : t0 0 = P.elt α ++ (P.elt β ++ P.elt γ) := by simp [ht0, inputStore]
  simp only [postD1, run_seq, run_prim, Prim.apply]
  rw [run_outG (o := 22) (a := 0) (by decide) _ t0 (by rw [e0]; simp [la])]
  set t1 := Function.update (Function.update t0 22 (t0 22 ++ MultiTapeTM.frame ((t0 0).take
    P.width))) 0 ((t0 0).drop P.width) with ht1
  have e10 : t1 0 = P.elt β ++ P.elt γ := by
    simp [ht1, e0, List.drop_left' la]
  have e122 : t1 22 = MultiTapeTM.frame (P.elt α) := by
    simp [ht1, e0, z 22 (by decide) (by decide), List.take_left' la]
  set t2 := Function.update t1 23 (t1 0) with ht2
  rw [run_emitW 20]
  set t3 := Function.update t2 20 (t2 20 ++ MultiTapeTM.frame (pwK P secK zLen)) with ht3
  have e30 : t3 0 = P.elt β ++ P.elt γ := by rw [ht3, ht2]; simp [e10]
  have e320 : t3 20 = MultiTapeTM.frame (pwK P secK zLen) := by
    rw [ht3, ht2, ht1]; simp [z 20 (by decide) (by decide)]
  have e322 : t3 22 = MultiTapeTM.frame (P.elt α) := by rw [ht3, ht2]; simp [e122]
  have e323 : t3 23 = P.elt β ++ P.elt γ := by rw [ht3, ht2]; simp [e10]
  have e31 : t3 1 = [] := by rw [ht3, ht2, ht1]; simp [z 1 (by decide) (by decide)]
  have e324 : t3 24 = [] := by rw [ht3, ht2, ht1]; simp [z 24 (by decide) (by decide)]
  rw [run_outG (o := 20) (a := 0) (by decide) _ t3 (by rw [e30]; simp [lb])]
  set t4 := Function.update (Function.update t3 20 (t3 20 ++ MultiTapeTM.frame ((t3 0).take
    P.width))) 0 ((t3 0).drop P.width) with ht4
  have e40 : t4 0 = P.elt γ := by rw [ht4]; simp [e30, List.drop_left' lb]
  have e420 : t4 20 = MultiTapeTM.frame (pwK P secK zLen) ++ MultiTapeTM.frame (P.elt β) := by
    rw [ht4]; simp [e30, e320, List.take_left' lb]
  rw [run_outG (o := 20) (a := 0) (by decide) _ t4 (by rw [e40]; simp [lc])]
  set t5 := Function.update (Function.update t4 20 (t4 20 ++ MultiTapeTM.frame ((t4 0).take
    P.width))) 0 ((t4 0).drop P.width) with ht5
  have e520 : t5 20 = encodeTuple [pwK P secK zLen, P.elt β, P.elt γ] := by
    rw [ht5]
    simp [e40, e420, List.take_of_length_le lc.le, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  have e51 : t5 1 = [] := by rw [ht5, ht4]; simp [e31]
  have e522 : t5 22 = MultiTapeTM.frame (P.elt α) := by rw [ht5, ht4]; simp [e322]
  have e523 : t5 23 = P.elt β ++ P.elt γ := by rw [ht5, ht4]; simp [e323]
  have e524 : t5 24 = [] := by rw [ht5, ht4]; simp [e324]
  have l5 : (t5 20).length = LH P secK zLen := by
    rw [e520, len_tuple3, lb, lc]; unfold LH; omega
  rw [run_outG (o := 1) (a := 20) (by decide) _ t5 (by rw [l5])]
  set t6 := Function.update (Function.update t5 1 (t5 1 ++ MultiTapeTM.frame ((t5 20).take
    (LH P secK zLen)))) 20 ((t5 20).drop (LH P secK zLen)) with ht6
  have e61 : t6 1 = MultiTapeTM.frame (encodeTuple [pwK P secK zLen, P.elt β, P.elt γ]) := by
    rw [ht6]
    simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 20 by decide), Function.update_self]
    rw [← l5, List.take_length, e520, e51, List.nil_append]
  have e622 : t6 22 = MultiTapeTM.frame (P.elt α) := by rw [ht6]; simp [e522]
  have e623 : t6 23 = P.elt β ++ P.elt γ := by rw [ht6]; simp [e523]
  have e624 : t6 24 = [] := by rw [ht6]; simp [e524]
  rw [run_emitW 24]
  set t7 := Function.update t6 24 (t6 24 ++ MultiTapeTM.frame (pwE p)) with ht7
  have e722 : t7 22 = MultiTapeTM.frame (P.elt α) := by rw [ht7]; simp [e622]
  have e724 : t7 24 = MultiTapeTM.frame (pwE p) := by rw [ht7]; simp [e624]
  have e71 : t7 1 = MultiTapeTM.frame (encodeTuple [pwK P secK zLen, P.elt β, P.elt γ]) := by
    rw [ht7]; simp [e61]
  have e723 : t7 23 = P.elt β ++ P.elt γ := by rw [ht7]; simp [e623]
  rw [run_moveN (o := 24) (x := 22) (by decide)]
  set t8 := Function.update (Function.update t7 24 (t7 24 ++ (t7 22).take (2 * P.width + 1))) 22
    ((t7 22).drop (2 * P.width + 1)) with ht8
  have hl : (MultiTapeTM.frame (P.elt α)).length = 2 * P.width + 1 := by
    rw [Prog.length_frame, la]
  have e824 : t8 24 = encodeTuple [pwE p, P.elt α] := by
    rw [ht8]
    simp only [Function.update_of_ne (show (24 : Fin 42) ≠ 22 by decide), Function.update_self]
    rw [e722, e724, ← hl, List.take_length]
    simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  have e81 : t8 1 = MultiTapeTM.frame (encodeTuple [pwK P secK zLen, P.elt β, P.elt γ]) := by
    rw [ht8]; simp [e71]
  have e823 : t8 23 = P.elt β ++ P.elt γ := by rw [ht8]; simp [e723]
  have l8 : (t8 24).length = LV P p := by
    rw [e824, len_tuple2, la]; unfold LV; omega
  rw [run_outG (o := 1) (a := 24) (by decide) _ t8 (by rw [l8])]
  set t9 := Function.update (Function.update t8 1 (t8 1 ++ MultiTapeTM.frame ((t8 24).take
    (LV P p)))) 24 ((t8 24).drop (LV P p)) with ht9
  have e923 : t9 23 = P.elt β ++ P.elt γ := by rw [ht9]; simp [e823]
  rw [run_outG (o := 1) (a := 23) (by decide) _ t9 (by rw [e923]; simp [lb])]
  have e91 : t9 1 = MultiTapeTM.frame (encodeTuple [pwK P secK zLen, P.elt β, P.elt γ]) ++
      MultiTapeTM.frame (encodeTuple [pwE p, P.elt α]) := by
    rw [ht9]
    simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 24 by decide), Function.update_self]
    rw [← l8, List.take_length, e824, e81]
  simp only [Function.update_of_ne (show (1 : Fin 42) ≠ 23 by decide), Function.update_self]
  rw [e91, e923, List.take_left' lb]

/-- Output `rest ++ frame (dec1 wh)` on `frame wh ++ rest`. -/
def postD3 (N nn : ℕ) : Prog 42 := moveN 1 0 nn ⨾ frmN 1 22 N

theorem out_D3 (wh R u : List Bool) (N nn : ℕ) (hw : wh.length < N) (hR : R.length ≤ nn) :
    run (postD3 N nn) (run coreT (run (setupZ N) (Function.update (inputStore 0
      (MultiTapeTM.frame wh ++ R)) 2 u))) 1 = R ++ MultiTapeTM.frame (StreamCipher.dec1 wh) := by
  set s0 := Function.update (inputStore (0 : Fin 42) (MultiTapeTM.frame wh ++ R)) 2 u with hs0
  have hb0 : ∀ j : Fin 42, j ≠ 0 → j ≠ 2 → s0 j = [] := by
    intro j h0 h2; simp [hs0, inputStore, h0, h2]
  obtain ⟨z22, z0, zo⟩ := run_setupZ N wh R s0 (by simp [hs0, inputStore])
    (fun j h1 h2 => hb0 j (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)) hw
  set s1 := run (setupZ N) s0 with hs1
  rw [coreT, run_nop]
  have e1 : s1 1 = [] := by rw [zo 1 (by decide) (by decide)]; exact hb0 1 (by decide) (by decide)
  simp only [postD3, run_seq]
  rw [run_moveN (o := 1) (x := 0) (by decide)]
  set s2 := Function.update (Function.update s1 1 (s1 1 ++ (s1 0).take nn)) 0 ((s1 0).drop nn)
    with hs2
  rw [run_frmN (o := 1) (a := 22) (by decide) N s2 (by
    simp [hs2, z22]; exact (length_dec1_le wh).trans hw.le)]
  simp [hs2, e1, z0, z22, List.take_of_length_le hR]

variable (P)

/-- The first stage of the DDH wrapper's preparation. -/
noncomputable def machD1 : Machine :=
  machB 0 coreT coreT (postD1 P p secK zLen) (3 * P.width)

/-- The bound on the KDF's output. -/
def ND (h : Impl KDF.sig) : ℕ := (h.machine KDF.Alg.eval).time + 1

/-- The bound on the inputs of the KDF call and of the last stage. -/
def nD (h : Impl KDF.sig) : ℕ := 4 * (LH P secK zLen + LV P p + P.width + ND h + 1)

/-- The last stage of the DDH wrapper's preparation. -/
noncomputable def machD3 (h : Impl KDF.sig) : Machine :=
  machB 0 (setupZ (ND h)) coreT (postD3 (ND h) (nD P p secK zLen h)) (nD P p secK zLen h)

/-- **The DDH wrapper's preparation**: the first stage, the KDF on the first frame, the last stage. -/
noncomputable def machD (h : Impl KDF.sig) : Machine :=
  (machD1 P p secK zLen).andThenLin
    ((Carry.onFirst (h.machine KDF.Alg.eval) (nD P p secK zLen h)).andThenLin
      (machD3 P p secK zLen h))

theorem lf_postD1 : (postD1 P p secK zLen).LoopFree :=
  ⟨lf_outG _ _ _, trivial, lf_emitW' _ _, lf_outG _ _ _, lf_outG _ _ _, lf_outG _ _ _,
    lf_emitW' _ _, lf_moveN _ _ _, lf_outG _ _ _, lf_outG _ _ _⟩

theorem cf_postD1 : (postD1 P p secK zLen).CoinFree :=
  cf_seq (cf_outG _ _ _) (cf_seq (cf_prim _) (cf_seq (cf_emitW _ _) (cf_seq (cf_outG _ _ _)
    (cf_seq (cf_outG _ _ _) (cf_seq (cf_outG _ _ _) (cf_seq (cf_emitW _ _) (cf_seq
      (NumberKit.coinFree_moveN _ _ _) (cf_seq (cf_outG _ _ _) (cf_outG _ _ _)))))))))

theorem shapeD1 : Shape 0 coreT coreT (postD1 P p secK zLen) (3 * 0 + 1 + pcount coreT)
    (pcount (postD1 P p secK zLen)) :=
  shapeT trivial (cf_prim _) (lf_postD1 P p secK zLen) (cf_postD1 P p secK zLen)

theorem lf_postD3 (N nn : ℕ) : (postD3 N nn).LoopFree := ⟨lf_moveN _ _ _, lf_frmN _ _ _⟩
theorem cf_postD3 (N nn : ℕ) : (postD3 N nn).CoinFree :=
  cf_seq (NumberKit.coinFree_moveN _ _ _) (cf_frmN _ _ _)

theorem shapeD3 (N nn : ℕ) : Shape 0 (setupZ N) coreT (postD3 N nn)
    (3 * 0 + 1 + pcount (setupZ N)) (pcount (postD3 N nn)) :=
  shapeT (lf_setupZ N) (cf_setupZ N) (lf_postD3 N nn) (cf_postD3 N nn)

variable {P}

/-- **The law of the DDH wrapper's preparation.** -/
theorem run_machD (h : Impl KDF.sig) (α β γ : ℕ) :
    (machD P p secK zLen h).run (P.elt α ++ P.elt β ++ P.elt γ) =
      ((h.machine KDF.Alg.eval).run (encodeTuple [pwK P secK zLen, P.elt β, P.elt γ])).map
        fun wh => encodeTuple [encodeTuple [pwE p, P.elt α], P.elt β, StreamCipher.dec1 wh] := by
  have la := length_elt (P := P) α
  have lb := length_elt (P := P) β
  have lc := length_elt (P := P) γ
  have hx : (P.elt α ++ P.elt β ++ P.elt γ).length ≤ 3 * P.width + 1 := by simp [la, lb, lc]; omega
  have hlh : (encodeTuple [pwK P secK zLen, P.elt β, P.elt γ]).length = LH P secK zLen := by
    rw [len_tuple3, lb, lc]; unfold LH; omega
  have hlv : (encodeTuple [pwE p, P.elt α]).length = LV P p := by
    rw [len_tuple2, la]; unfold LV; omega
  set R := MultiTapeTM.frame (encodeTuple [pwE p, P.elt α]) ++ MultiTapeTM.frame (P.elt β)
    with hR
  have hRl : R.length = 2 * LV P p + 2 * P.width + 2 := by
    rw [hR, List.length_append, Prog.length_frame, Prog.length_frame, hlv, lb]; ring
  rw [machD, Machine.run_andThenLin, machD1, run_machB_zero (shapeD1 P p secK zLen) _ _ hx,
    out_D1, PMF.pure_bind, Machine.run_andThenLin, List.append_assoc,
    Carry.run_onFirst _ _ _ _ (by
      rw [List.length_append, Prog.length_frame, hlh, hRl]; unfold nD; omega),
    PMF.bind_map]
  rw [← hR]
  have : ∀ wh ∈ ((h.machine KDF.Alg.eval).run
      (encodeTuple [pwK P secK zLen, P.elt β, P.elt γ])).support,
      (Function.comp (machD3 P p secK zLen h).run (fun w => MultiTapeTM.frame w ++ R)) wh =
        PMF.pure (encodeTuple [encodeTuple [pwE p, P.elt α], P.elt β, StreamCipher.dec1 wh]) := by
    intro wh hwh
    have hwl := length_le_time_of_mem _ _ _ hwh
    simp only [Function.comp_apply]
    rw [machD3, run_machB_zero (shapeD3 _ _) _ _ (by
      rw [List.length_append, Prog.length_frame, hRl]; unfold nD ND; omega),
      out_D3 wh R [] _ _ (by unfold ND; omega) (by rw [hRl]; unfold nD; omega)]
    simp [hR, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  rw [Probability.PMF.bind_congr_on_support _ _ _ this]
  rfl

end D

/-! ### Costs -/

section Cost

variable (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
  (e : Impl Cipher.sig)

theorem cost_machQ (hv : P.Valid) :
    (machQ P p secK zLen t).cost ≤ KM * X P p secK secS zLen t h e ^ 4 := by
  have hs := sizes p secK secS zLen t h e hv
  have hX1 := one_le_X P p secK secS zLen t h e
  have hz : zLen ≤ X P p secK secS zLen t h e := by simp only [X, ElGamal.sizeX]; omega
  refine machCost (shapeQ P p secK zLen t _) size_coreA _ _ hX1 ?_ ?_ (by unfold nQ; omega)
  · simp only [AQ, setupQ, pcount, pcount_setupC, DHM.pcount_dropN, pcount_rd,
      List.length_singleton]; omega
  · simp only [BQ, postQ, pcount, pcount_outG, DHM.pcount_emitW, pcount_moveN, LV,
      Prog.length_frame, NQ]; omega

/-- The constant of the DDH wrapper's preparation. -/
def KD : ℕ := 500000 ^ 2 * KM ^ 2 * 15923000

theorem cost_machD (hv : P.Valid) :
    (machD P p secK zLen h).cost ≤ KD * X P p secK secS zLen t h e ^ 10 := by
  have hs := sizes p secK secS zLen t h e hv
  have hX1 := one_le_X P p secK secS zLen t h e
  have hNb := Nb_le P p secK secS zLen t h e
  have hH : (h.machine KDF.Alg.eval).cost ≤ X P p secK secS zLen t h e := by
    show (h.machine KDF.Alg.eval).time + (h.machine KDF.Alg.eval).descLen ≤ _
    simp only [X, ElGamal.sizeX, KDF.cost]; omega
  have hT : (h.machine KDF.Alg.eval).time ≤ X P p secK secS zLen t h e := by
    simp only [X, ElGamal.sizeX, KDF.cost]; omega
  have l1 := len_pwE p
  have l2 := len_pwK P secK zLen
  have hLV' : LH P secK zLen + LV P p + P.width ≤ 20 * X P p secK secS zLen t h e := by
    simp only [LH, LV, X, ElGamal.sizeX] at l1 l2 ⊢; omega
  have hnD : nD P p secK zLen h ≤ 100 * X P p secK secS zLen t h e := by
    unfold nD ND; omega
  have c1 : (machD1 P p secK zLen).cost ≤ KM * X P p secK secS zLen t h e ^ 4 := by
    refine machCost (shapeD1 P p secK zLen) size_coreT _ _ hX1 ?_ ?_ (by omega)
    · simp only [coreT, Prog.nop, pcount]; omega
    · simp only [postD1, pcount, pcount_outG, DHM.pcount_emitW, pcount_moveN, Prog.length_frame]
      omega
  have c3 : (machD3 P p secK zLen h).cost ≤ KM * X P p secK secS zLen t h e ^ 4 := by
    refine machCost (shapeD3 _ _) size_coreT _ _ hX1 ?_ ?_ (by omega)
    · simp only [setupZ, pcount, pcount_rdN, pcount_dec1P, ND]; omega
    · simp only [postD3, pcount, pcount_frmN, pcount_moveN, ND]; omega
  have c2 := onFirstCost (h.machine KDF.Alg.eval) (nD P p secK zLen h) _ hX1 hH (by omega)
  have i1 := Machine.cost_andThenLin_le_mul
    (Carry.onFirst (h.machine KDF.Alg.eval) (nD P p secK zLen h)) (machD3 P p secK zLen h)
  have i2 := Machine.cost_andThenLin_le_mul (machD1 P p secK zLen)
    ((Carry.onFirst (h.machine KDF.Alg.eval) (nD P p secK zLen h)).andThenLin
      (machD3 P p secK zLen h))
  set Y := X P p secK secS zLen t h e
  unfold machD
  calc _ ≤ 500000 * (machD1 P p secK zLen).cost *
        ((Carry.onFirst (h.machine KDF.Alg.eval) (nD P p secK zLen h)).andThenLin
          (machD3 P p secK zLen h)).cost := i2
    _ ≤ 500000 * (KM * Y ^ 4) * (500000 * (15923000 * Y ^ 2) * (KM * Y ^ 4)) := by
        gcongr
        exact i1.trans (by gcongr)
    _ = KD * Y ^ 10 := by unfold KD; ring

end Cost

/-- **The preparation kit of the KDF wrapper.** -/
noncomputable def preKDFKit (P : DLog.ZpParams) (hv : P.Valid) (p : PKE.Params)
    (secK secS zLen t : ℕ) (h : Impl KDF.sig) (e : Impl Cipher.sig) :
    ElGamalR.PreKDFKit P p secK secS zLen t h e KM 4 where
  M := machQ P p secK zLen t
  law β z hz := by
    rw [show KDF.paramsWord (ElGamal.kdfParams P secK zLen) = pwK P secK zLen from rfl,
      run_machQ p secK zLen hv t β z hz]
    rfl
  cost_le := cost_machQ P p secK secS zLen t h e hv

/-- **The preparation kit of the DDH wrapper.** -/
noncomputable def preDDHKit (P : DLog.ZpParams) (hv : P.Valid) (p : PKE.Params)
    (secK secS zLen t : ℕ) (h : Impl KDF.sig) (e : Impl Cipher.sig) :
    ElGamalR.PreDDHKit P p secK secS zLen t h e KD 10 where
  M := machD P p secK zLen h
  law α β γ := by
    rw [run_machD p secK zLen h α β γ, KDF.eval, Glue.out1_eq_map _ _ rfl, PMF.map_comp]
    rfl
  cost_le := cost_machD P p secK secS zLen t h e hv

theorem preDDHKit_exists' :
    ∃ c d : ℕ, ∀ (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ)
      (h : Impl KDF.sig) (e : Impl Cipher.sig), P.Valid →
      Nonempty (ElGamalR.PreDDHKit P p secK secS zLen t h e c d) :=
  ⟨KD, 10, fun P p secK secS zLen t h e hv => ⟨preDDHKit P hv p secK secS zLen t h e⟩⟩

theorem preKDFKit_exists' :
    ∃ c d : ℕ, ∀ (P : DLog.ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ)
      (h : Impl KDF.sig) (e : Impl Cipher.sig), P.Valid →
      Nonempty (ElGamalR.PreKDFKit P p secK secS zLen t h e c d) :=
  ⟨KM, 4, fun P p secK secS zLen t h e hv => ⟨preKDFKit P hv p secK secS zLen t h e⟩⟩

end Foundations.ElGamalP
