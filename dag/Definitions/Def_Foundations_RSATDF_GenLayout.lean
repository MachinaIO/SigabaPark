import Definitions.Def_Foundations_RSATDF_MachSpecs
import Definitions.Def_Foundations_RSATDF_FrameCall
import Definitions.Def_Foundations_DH_Machines
import SigabaNeoStd.Machines.Prog.LoadB
import SigabaNeoStd.Machines.Prog.FrameSize

/-!
# The RSA key generator machine: tape layout and framed calls

Layout of the framed program of the RSA key generator (`Foundations.RSATDF.Gen.gSpec`):

* `Cfg`: the two abstract programs it calls, the primality test `P` (`kP` tapes, input `i0`,
  answer `o`) and the modular-inverse program `Q` (`kQ` tapes, inputs `i1`, `i2`, flag `f`,
  result `oQ`).
* Tapes: `K = NM + kP + kQ`; the `NM = 39` main tapes (`eM`) hold a register file
  `r : Fin NM → List Bool`, the next `kP` tapes (`eP`) are the region of `P`, the last `kQ` tapes
  (`eQ`) the region of `Q`. `St r` is the store of a register file with blank regions.
* `M p`: a program `p` on the main tapes only (a frame), `run_M`.
* `callP src flag`: copy register `src` onto `P`'s input tape, run `P` framed on its region, copy
  the answer into register `flag`, clear the region (`run_callP`). `callQ a1 a2 flag out` likewise
  for `Q` (`run_callQ`).
* Static bounds: `HX p A A' t` (from any per-tape bound below the main vector `A` with blank
  regions, `p` ends below `A'` with blank regions, within time `t`), with the rules for frames of
  main programs (`HX_M`), calls (`HX_callP`, `HX_callQ`, which only need the inputs below the
  length at which the called program's bounds are known), sequencing (`HX_seq`) and loops
  (`HX_loop`).
-/

namespace Foundations.RSATDF.Gen

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog

/-- The number of main tapes. -/
abbrev NM : ℕ := 39

/-- A register file on the main tapes. -/
abbrev Regs := Store NM

/-- The two called programs. -/
structure Cfg where
  kP : ℕ
  P : Prog kP
  i0 : Fin kP
  o : Fin kP
  kQ : ℕ
  Q : Prog kQ
  i1 : Fin kQ
  i2 : Fin kQ
  f : Fin kQ
  oQ : Fin kQ

namespace Cfg

variable (c : Cfg)

/-- The number of tapes. -/
abbrev K : ℕ := NM + c.kP + c.kQ

/-- The main tapes. -/
def eM : Fin NM ↪ Fin c.K :=
  ⟨fun j => ⟨j.val, by have := j.isLt; simp only [K]; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- The region of `P`. -/
def eP : Fin c.kP ↪ Fin c.K :=
  ⟨fun j => ⟨NM + j.val, by have := j.isLt; simp only [K]; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- The region of `Q`. -/
def eQ : Fin c.kQ ↪ Fin c.K :=
  ⟨fun j => ⟨NM + c.kP + j.val, by have := j.isLt; simp only [K]; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp] theorem eM_val (j : Fin NM) : (c.eM j).val = j.val := rfl
@[simp] theorem eP_val (j : Fin c.kP) : (c.eP j).val = NM + j.val := rfl
@[simp] theorem eQ_val (j : Fin c.kQ) : (c.eQ j).val = NM + c.kP + j.val := rfl

theorem eM_ne_eP (j : Fin NM) (j' : Fin c.kP) : c.eM j ≠ c.eP j' := by
  intro h; have := congrArg Fin.val h; simp at this; omega
theorem eM_ne_eQ (j : Fin NM) (j' : Fin c.kQ) : c.eM j ≠ c.eQ j' := by
  intro h; have := congrArg Fin.val h; simp at this; omega
theorem eP_ne_eQ (j : Fin c.kP) (j' : Fin c.kQ) : c.eP j ≠ c.eQ j' := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- Every tape is a main tape or in one of the two regions. -/
theorem tape_cases (t : Fin c.K) :
    (∃ j, t = c.eM j) ∨ (∃ j, t = c.eP j) ∨ (∃ j, t = c.eQ j) := by
  by_cases h1 : t.val < NM
  · exact Or.inl ⟨⟨t.val, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : t.val < NM + c.kP
    · exact Or.inr (Or.inl ⟨⟨t.val - NM, by omega⟩, Fin.ext (by simp; omega)⟩)
    · exact Or.inr (Or.inr ⟨⟨t.val - NM - c.kP, by have := t.isLt; simp only [K] at this; omega⟩,
        Fin.ext (by simp; omega)⟩)

/-- The store of a register file, with blank regions. -/
def St (r : Regs) : Store c.K := fun i => if h : i.val < NM then r ⟨i.val, h⟩ else []

@[simp] theorem St_eM (r : Regs) (j : Fin NM) : c.St r (c.eM j) = r j := by
  unfold St; rw [dif_pos (show (c.eM j).val < NM from j.isLt)]; rfl
@[simp] theorem St_eP (r : Regs) (j : Fin c.kP) : c.St r (c.eP j) = [] := by
  unfold St; rw [dif_neg (by rw [eP_val]; omega)]
@[simp] theorem St_eQ (r : Regs) (j : Fin c.kQ) : c.St r (c.eQ j) = [] := by
  unfold St; rw [dif_neg (by rw [eQ_val]; omega)]

theorem St_comp (r : Regs) : (fun j => c.St r (c.eM j)) = r := funext fun j => c.St_eM r j

/-- **Equality with a register-file store**, tape by tape. -/
theorem eq_St {s : Store c.K} {r : Regs} (hM : ∀ j, s (c.eM j) = r j) (hP : ∀ j, s (c.eP j) = [])
    (hQ : ∀ j, s (c.eQ j) = []) : s = c.St r := by
  funext t
  rcases c.tape_cases t with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [hM, St_eM]
  · rw [hP, St_eP]
  · rw [hQ, St_eQ]

theorem update_St (r : Regs) (j : Fin NM) (v : List Bool) :
    Function.update (c.St r) (c.eM j) v = c.St (Function.update r j v) := by
  refine c.eq_St (fun j' => ?_) (fun j' => ?_) (fun j' => ?_)
  · by_cases h : j' = j
    · subst h; simp
    · rw [Function.update_of_ne (fun e => h (c.eM.injective e)), Function.update_of_ne h, St_eM]
  · rw [Function.update_of_ne (c.eM_ne_eP j j').symm, St_eP]
  · rw [Function.update_of_ne (c.eM_ne_eQ j j').symm, St_eQ]

theorem inputStore_St (j : Fin NM) (w : List Bool) :
    inputStore (c.eM j) w = c.St (inputStore j w) := by
  have : (fun _ : Fin c.K => ([] : List Bool)) = c.St (fun _ => []) :=
    c.eq_St (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rw [inputStore, inputStore, this, update_St]

/-! ### Main programs -/

/-- A program on the main tapes. -/
def M (p : Prog NM) : XProg c.K := .frame c.eM (.prog p)

theorem extend_eM (g : Regs) (r : Regs) : Function.extend c.eM g (c.St r) = c.St g := by
  refine c.eq_St (fun j => c.eM.injective.extend_apply _ _ _) (fun j => ?_) (fun j => ?_)
  · rw [Function.extend_apply' _ _ _ (fun ⟨j', h⟩ => c.eM_ne_eP j' j h), St_eP]
  · rw [Function.extend_apply' _ _ _ (fun ⟨j', h⟩ => c.eM_ne_eQ j' j h), St_eQ]

/-- **A main program acts on the register file.** -/
theorem run_M (p : Prog NM) (r : Regs) :
    Prog.run (XProg.flat (c.M p)) (c.St r) = c.St (Prog.run p r) := by
  rw [M, XProg.run_flat_frame, St_comp, extend_eM]

end Cfg

/-! ### Clearing a list of tapes -/

section Clears

variable {k : ℕ}

/-- Clear the tapes of `l` (`z` is any tape, for the empty list). -/
def clears (z : Fin k) : List (Fin k) → Prog k
  | [] => .prim (.copy z z)
  | t :: ts => .seq (.prim (.clear t)) (clears z ts)

theorem run_clears (z : Fin k) : ∀ (l : List (Fin k)) (s : Store k),
    Prog.run (clears z l) s = fun t => if t ∈ l then [] else s t
  | [], s => by funext t; simp [clears, run_prim, Prim.apply]
  | x :: l, s => by
    rw [clears, run_seq, run_prim, run_clears z l]
    funext t
    by_cases h1 : t ∈ l
    · simp [h1]
    · by_cases h2 : t = x
      · subst h2; simp [Prim.apply]
      · simp [Prim.apply, h1, h2]

theorem lenBoundT_clears (z : Fin k) : ∀ (l : List (Fin k)) (ℓ : Fin k → ℕ),
    Prog.lenBoundT (clears z l) ℓ = fun t => if t ∈ l then 0 else ℓ t
  | [], ℓ => by funext t; simp [clears, Prog.lenBoundT, Prim.lenT]
  | x :: l, ℓ => by
    rw [clears, Prog.lenBoundT, Prog.lenBoundT, lenBoundT_clears z l]
    funext t
    by_cases h1 : t ∈ l
    · simp [h1]
    · by_cases h2 : t = x
      · subst h2; simp [Prim.lenT]
      · simp [Prim.lenT, h1, h2]

theorem lf_clears (z : Fin k) : ∀ l : List (Fin k), (clears z l).LoopFree
  | [] => trivial
  | _ :: l => ⟨trivial, lf_clears z l⟩

theorem pcount_clears (z : Fin k) : ∀ l : List (Fin k), pcount (clears z l) = l.length + 1
  | [] => rfl
  | _ :: l => by simp only [clears, pcount, pcount_clears z l, List.length_cons]; ring

theorem cf_clears (z : Fin k) : ∀ l : List (Fin k), (clears z l).CoinFree
  | [] => rfl
  | _ :: l => by simpa [Prog.CoinFree, clears, Prog.coinFreeB] using cf_clears z l

theorem wf_clears (z : Fin k) : ∀ l : List (Fin k), (clears z l).WF
  | [] => trivial
  | _ :: l => ⟨trivial, wf_clears z l⟩

end Clears

namespace Cfg

variable (c : Cfg)

/-! ### Framed calls -/

/-- **Call `P`** on register `src`, answer into register `flag`. -/
def callP (src flag : Fin NM) : XProg c.K :=
  .seq (.prog (.prim (.copy (c.eP c.i0) (c.eM src))))
    (.seq (.frame c.eP (.prog c.P))
      (.prog (.seq (.prim (.copy (c.eM flag) (c.eP c.o))) (clears (c.eM 0) (List.ofFn c.eP)))))

/-- **Call `Q`** on registers `a1`, `a2`; flag into `flag`, result into `out`. -/
def callQ (a1 a2 flag out : Fin NM) : XProg c.K :=
  .seq (.prog (.seq (.prim (.copy (c.eQ c.i1) (c.eM a1))) (.prim (.copy (c.eQ c.i2) (c.eM a2)))))
    (.seq (.frame c.eQ (.prog c.Q))
      (.prog (.seq (.prim (.copy (c.eM flag) (c.eQ c.f)))
        (.seq (.prim (.copy (c.eM out) (c.eQ c.oQ))) (clears (c.eM 0) (List.ofFn c.eQ))))))

/-- The input store of `Q` on two words. -/
def inQ (a b : List Bool) : Store c.kQ := Function.update (inputStore c.i1 a) c.i2 b

theorem mem_ofFn_eP (t : Fin c.K) : t ∈ List.ofFn c.eP ↔ ∃ j, c.eP j = t := List.mem_ofFn
theorem mem_ofFn_eQ (t : Fin c.K) : t ∈ List.ofFn c.eQ ↔ ∃ j, c.eQ j = t := List.mem_ofFn

theorem eM_not_mem_P (j : Fin NM) : c.eM j ∉ List.ofFn c.eP := by
  rw [mem_ofFn_eP]; rintro ⟨j', h⟩; exact c.eM_ne_eP j j' h.symm
theorem eQ_not_mem_P (j : Fin c.kQ) : c.eQ j ∉ List.ofFn c.eP := by
  rw [mem_ofFn_eP]; rintro ⟨j', h⟩; exact c.eP_ne_eQ j' j h
theorem eP_mem_P (j : Fin c.kP) : c.eP j ∈ List.ofFn c.eP := by
  rw [mem_ofFn_eP]; exact ⟨j, rfl⟩
theorem eM_not_mem_Q (j : Fin NM) : c.eM j ∉ List.ofFn c.eQ := by
  rw [mem_ofFn_eQ]; rintro ⟨j', h⟩; exact c.eM_ne_eQ j j' h.symm
theorem eP_not_mem_Q (j : Fin c.kP) : c.eP j ∉ List.ofFn c.eQ := by
  rw [mem_ofFn_eQ]; rintro ⟨j', h⟩; exact c.eP_ne_eQ j j' h.symm
theorem eQ_mem_Q (j : Fin c.kQ) : c.eQ j ∈ List.ofFn c.eQ := by
  rw [mem_ofFn_eQ]; exact ⟨j, rfl⟩

/-- **The run of a call of `P`.** -/
theorem run_callP (src flag : Fin NM) (r : Regs) :
    Prog.run (XProg.flat (c.callP src flag)) (c.St r) =
      c.St (Function.update r flag (Prog.run c.P (inputStore c.i0 (r src)) c.o)) := by
  set s1 := Function.update (c.St r) (c.eP c.i0) (r src) with hs1
  have hv : (fun j => s1 (c.eP j)) = inputStore c.i0 (r src) := by
    funext j
    by_cases h : j = c.i0
    · subst h; simp [hs1, inputStore]
    · rw [hs1, Function.update_of_ne (fun e => h (c.eP.injective e)), St_eP, inputStore,
        Function.update_of_ne h]
  have e1 : Prog.run (XProg.flat (c.callP src flag)) (c.St r) =
      Prog.run (clears (c.eM 0) (List.ofFn c.eP))
        (Function.update (Prog.run (XProg.flat (.frame c.eP (.prog c.P))) s1) (c.eM flag)
          (Prog.run (XProg.flat (.frame c.eP (.prog c.P))) s1 (c.eP c.o))) := by
    simp only [callP, XProg.flat, run_seq, run_prim, Prim.apply, St_eM, hs1]
  rw [e1, run_clears, XProg.run_flat_frame_apply, hv]
  refine c.eq_St (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · rw [if_neg (c.eM_not_mem_P j)]
    by_cases h : j = flag
    · subst h; simp
    · rw [Function.update_of_ne (fun e => h (c.eM.injective e)), Function.update_of_ne h,
        XProg.run_flat_frame_other _ _ _ _ (fun j' e => c.eM_ne_eP j j' e.symm), hs1,
        Function.update_of_ne (c.eM_ne_eP j c.i0), St_eM]
  · rw [if_pos (c.eP_mem_P j)]
  · rw [if_neg (c.eQ_not_mem_P j), Function.update_of_ne (c.eM_ne_eQ flag j).symm,
      XProg.run_flat_frame_other _ _ _ _ (fun j' e => c.eP_ne_eQ j' j e), hs1,
      Function.update_of_ne (c.eP_ne_eQ c.i0 j).symm, St_eQ]

/-- **The run of a call of `Q`.** -/
theorem run_callQ (a1 a2 flag out : Fin NM) (r : Regs) :
    Prog.run (XProg.flat (c.callQ a1 a2 flag out)) (c.St r) =
      c.St (Function.update (Function.update r flag (Prog.run c.Q (c.inQ (r a1) (r a2)) c.f)) out
        (Prog.run c.Q (c.inQ (r a1) (r a2)) c.oQ)) := by
  set s1 := Function.update (Function.update (c.St r) (c.eQ c.i1) (r a1)) (c.eQ c.i2) (r a2)
    with hs1
  have hv : (fun j => s1 (c.eQ j)) = c.inQ (r a1) (r a2) := by
    funext j
    rw [inQ, hs1]
    by_cases h2 : j = c.i2
    · subst h2; simp
    · rw [Function.update_of_ne (fun e => h2 (c.eQ.injective e)), Function.update_of_ne h2]
      by_cases h1 : j = c.i1
      · subst h1; simp [inputStore]
      · rw [Function.update_of_ne (fun e => h1 (c.eQ.injective e)), St_eQ, inputStore,
          Function.update_of_ne h1]
  set s2 := Prog.run (XProg.flat (.frame c.eQ (.prog c.Q))) s1 with hs2
  have e1 : Prog.run (XProg.flat (c.callQ a1 a2 flag out)) (c.St r) =
      Prog.run (clears (c.eM 0) (List.ofFn c.eQ))
        (Function.update (Function.update s2 (c.eM flag) (s2 (c.eQ c.f))) (c.eM out)
          (s2 (c.eQ c.oQ))) := by
    simp only [callQ, XProg.flat, run_seq, run_prim, Prim.apply, hs2, hs1,
      Function.update_of_ne (c.eM_ne_eQ a2 c.i1), St_eM]
    congr 1
    rw [Function.update_of_ne (c.eM_ne_eQ flag c.oQ).symm]
  rw [e1, run_clears, hs2, XProg.run_flat_frame_apply, XProg.run_flat_frame_apply, hv]
  refine c.eq_St (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · rw [if_neg (c.eM_not_mem_Q j)]
    by_cases ho : j = out
    · subst ho; simp
    · rw [Function.update_of_ne (fun e => ho (c.eM.injective e)), Function.update_of_ne ho]
      by_cases hf : j = flag
      · subst hf; simp
      · rw [Function.update_of_ne (fun e => hf (c.eM.injective e)), Function.update_of_ne hf,
          XProg.run_flat_frame_other _ _ _ _ (fun j' e => c.eM_ne_eQ j j' e.symm), hs1,
          Function.update_of_ne (c.eM_ne_eQ j c.i2), Function.update_of_ne (c.eM_ne_eQ j c.i1),
          St_eM]
  · rw [if_neg (c.eP_not_mem_Q j), Function.update_of_ne (c.eM_ne_eP out j).symm,
      Function.update_of_ne (c.eM_ne_eP flag j).symm,
      XProg.run_flat_frame_other _ _ _ _ (fun j' e => c.eP_ne_eQ j j' e.symm), hs1,
      Function.update_of_ne (c.eP_ne_eQ j c.i2), Function.update_of_ne (c.eP_ne_eQ j c.i1), St_eP]
  · rw [if_pos (c.eQ_mem_Q j)]

end Cfg

end Foundations.RSATDF.Gen
