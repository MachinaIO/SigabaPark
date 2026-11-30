import Definitions.Def_Foundations_Impl_GGM_HMTable
import SigabaNeoStd.Machines.Prog.Sample

/-!
# Polynomial-cost glue machines (replacements for the table machines `Glue.fixM` / `Glue.randM`)

The glue machines `Glue.fixM L h d` and `Glue.randM L m h d` (`Def_Foundations_PRFMAC_Machines`)
compute an arbitrary word function on inputs at most `L` long; they are picked by
`Classical.choose` from bare existence statements, so nothing bounds their cost (their natural
descriptions are lookup tables over all `2^L` inputs). Reductions whose constants must be uniform
in the parameters (`*_uniform` nodes) cannot use them. This file packages the common glue patterns
as **explicit loop-free tape programs** on `42` tapes, compiled by `GGMHM.pM` (input on tape `0`,
output on tape `41`), whose cost is `≤ KM · (n + pcount P + 1)^2` (`GGMHM.cost_pM_le`) with `n`
the input bound and `pcount P` the number of primitives (polynomial in the word lengths).

## Kit

* `rep o P m`: `m` copies of `P` in sequence (`run_rep`: the `m`-th iterate), `pcount = m · pcount P + 1`.
  Unrolled loops over fixed lengths:
  * `mvL i j m`: append the first `m` bits of `j` to `i`, dropping them from `j` (`run_mvL`);
  * `dropL j m`: drop the first `m` bits of `j` (`run_dropL`);
  * `zerosL o m`: append `0^m` to `o` (`run_zerosL`).
* `coinsL r b m`: shift `m` fair coins into the end of tape `r` (`b` a scratch tape):
  `law_coinsL`: the law is `(uniformList m).map (fun w => update s r (s r ++ w))`.
* **Parse a framed input** `encodeTuple ws` onto the tapes `ins` (`rdL x d B ins`, `run_rdL`):
  the parsed store is `ld ins ws` (the blank store with `ins[i] := ws[i]`).
* **The two glue machines**, for any loop-free coin-free *core* program `Q` acting on `ld ins ws`:
  * `parseM ins Q B n` (deterministic): `run_parseM`:
    `encodeTuple ws ↦ PMF.pure (run Q (ld ins ws) 41)`;
  * `parseCM ins m Q B n` (randomized, `m` fair coins on tape `38`): `run_parseCM`:
    `encodeTuple ws ↦ (uniformList m).map (fun c => run Q (update (ld ins ws) 38 c) 41)`.
  The output is usually written with `GGMHM.frmL 41 B outs` (`run_frmL`: `encodeTuple (outs.map s)`),
  so the machine maps a tuple to a tuple.
  Input destinations must be distinct and exclude tapes `0` (input), `37` (coin scratch),
  `38` (coins) and `39` (parse flag). The machine reads its output from tape `41`.
* With `A = n + |ins| (8B + 2) + pcount Q`, the deterministic cost is at most `KM · (A + 2)^2`
  and the randomized cost is at most `KM · (A + 3m + 3)^2` (`cost_parseM_le`, `cost_parseCM_le`).

## How to use (e.g. for the Lamport / Winternitz reductions)

To replace `fixM L h d` used on inputs `encodeTuple ws` (with known component lengths `< B`):
write a core `Q` (unrolled loops `rep`/`mvL`/`dropL`, `GGMHM.frmL` to frame outputs,
`Prog.putW` for constant words), prove `run Q (ld ins ws) 41 = h (encodeTuple ws)` on the inputs
that occur, and use `parseM ins Q B n`; for `randM L m h d` use `parseCM` and prove the core's
output from the coin word `c` on tape `38`. Uniform *indices* (`[0, N)` for `N` not a power of
two) are not exactly samplable from fair coins by a loop-free program; sample bits and map them.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.GlueP

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.GGMHM
open Foundations.ElGamalM

variable {k : ℕ}

/-! ### Unrolled repetition -/

/-- `m` copies of `P` in sequence (`o` names the tape of the empty program). -/
def rep (o : Fin k) (P : Prog k) : ℕ → Prog k
  | 0 => Prog.nop o
  | m + 1 => P ⨾ rep o P m

theorem run_rep (o : Fin k) (P : Prog k) : ∀ (m : ℕ) (s : Store k),
    run (rep o P m) s = (run P)^[m] s
  | 0, s => by simp [rep]
  | m + 1, s => by rw [rep, run_seq, run_rep o P m, Function.iterate_succ_apply]

theorem lf_rep (o : Fin k) {P : Prog k} (h : P.LoopFree) : ∀ m, (rep o P m).LoopFree
  | 0 => by simp [rep, Prog.nop, Prog.LoopFree]
  | m + 1 => ⟨h, lf_rep o h m⟩

theorem cf_rep (o : Fin k) {P : Prog k} (h : P.CoinFree) : ∀ m, (rep o P m).CoinFree
  | 0 => rfl
  | m + 1 => by
    have := cf_rep o h m
    simp only [Prog.CoinFree] at h this ⊢
    simp [rep, Prog.coinFreeB, h, this]

theorem pcount_rep (o : Fin k) (P : Prog k) : ∀ m, pcount (rep o P m) = m * pcount P + 1
  | 0 => by simp [rep, pcount, Prog.nop]
  | m + 1 => by simp only [rep, pcount, pcount_rep o P m]; ring

/-! ### Unrolled word moves -/

/-- Append the first `m` bits of `j` to `i`, dropping them from `j`. -/
def mvL (i j : Fin k) (m : ℕ) : Prog k := rep i (.prim (.snocHead i j) ⨾ .prim (.tail j)) m

theorem run_mvL {i j : Fin k} (hij : i ≠ j) : ∀ (m : ℕ) (s : Store k),
    run (mvL i j m) s =
      Function.update (Function.update s i (s i ++ (s j).take m)) j ((s j).drop m)
  | 0, s => by simp [mvL, rep, Function.update_eq_self]
  | m + 1, s => by
    have e := run_mvL hij m
    simp only [mvL, rep, run_seq, run_prim, Prim.apply] at e ⊢
    rw [e]
    clear e
    have hji : j ≠ i := hij.symm
    funext t
    rcases hs : s j with _ | ⟨a, l⟩
    · by_cases hj : t = j
      · rw [hj]; simp [Function.update_apply, hs, hji]
      · by_cases hi : t = i
        · rw [hi]; simp [Function.update_apply, hs, hij, hji]
        · simp [Function.update_apply, hj, hi]
    · by_cases hj : t = j
      · rw [hj]; simp [Function.update_apply, hs, hji]
      · by_cases hi : t = i
        · rw [hi]; simp [Function.update_apply, hs, hij, hji, List.take_succ_cons]
        · simp [Function.update_apply, hj, hi]

theorem lf_mvL (i j : Fin k) (m : ℕ) : (mvL i j m).LoopFree := by
  unfold mvL; exact lf_rep _ (P := .prim (.snocHead i j) ⨾ .prim (.tail j)) ⟨trivial, trivial⟩ m
theorem cf_mvL (i j : Fin k) (m : ℕ) : (mvL i j m).CoinFree := by
  unfold mvL; exact cf_rep _ (P := .prim (.snocHead i j) ⨾ .prim (.tail j)) rfl m
theorem pcount_mvL (i j : Fin k) (m : ℕ) : pcount (mvL i j m) = 2 * m + 1 := by
  rw [mvL, pcount_rep]; simp [pcount]; ring

/-- Drop the first `m` bits of `j`. -/
def dropL (j : Fin k) (m : ℕ) : Prog k := rep j (.prim (.tail j)) m

theorem run_dropL (j : Fin k) : ∀ (m : ℕ) (s : Store k),
    run (dropL j m) s = Function.update s j ((s j).drop m)
  | 0, s => by simp [dropL, rep, Function.update_eq_self]
  | m + 1, s => by
    have e := run_dropL j m
    simp only [dropL, rep, run_seq, run_prim, Prim.apply] at e ⊢
    rw [e]
    funext t
    simp only [Function.update_apply]
    split_ifs with h
    · subst h; simp [List.tail_drop, List.drop_drop, add_comm]
    · rfl

theorem lf_dropL (j : Fin k) (m : ℕ) : (dropL j m).LoopFree := by
  unfold dropL; exact lf_rep _ (P := .prim (.tail j)) trivial m
theorem cf_dropL (j : Fin k) (m : ℕ) : (dropL j m).CoinFree := by
  unfold dropL; exact cf_rep _ (P := .prim (.tail j)) rfl m
theorem pcount_dropL (j : Fin k) (m : ℕ) : pcount (dropL j m) = m + 1 := by
  rw [dropL, pcount_rep]; simp [pcount]

/-- Append `0^m` to `o`. -/
def zerosL (o : Fin k) (m : ℕ) : Prog k := rep o (.prim (.snoc o false)) m

theorem run_zerosL (o : Fin k) : ∀ (m : ℕ) (s : Store k),
    run (zerosL o m) s = Function.update s o (s o ++ List.replicate m false)
  | 0, s => by simp [zerosL, rep, Function.update_eq_self]
  | m + 1, s => by
    have e := run_zerosL o m
    simp only [zerosL, rep, run_seq, run_prim, Prim.apply] at e ⊢
    rw [e]
    funext t
    simp only [Function.update_apply]
    split_ifs with h
    · subst h; simp [List.replicate_succ]
    · rfl

theorem lf_zerosL (o : Fin k) (m : ℕ) : (zerosL o m).LoopFree := by
  unfold zerosL; exact lf_rep _ (P := .prim (.snoc o false)) trivial m
theorem cf_zerosL (o : Fin k) (m : ℕ) : (zerosL o m).CoinFree := by
  unfold zerosL; exact cf_rep _ (P := .prim (.snoc o false)) rfl m
theorem pcount_zerosL (o : Fin k) (m : ℕ) : pcount (zerosL o m) = m + 1 := by
  rw [zerosL, pcount_rep]; simp [pcount]

/-! ### Fair coins -/

/-- Shift `m` fair coins into the end of tape `r` (`b` a scratch tape, blank afterwards). -/
def coinsL (r b : Fin k) : ℕ → Prog k
  | 0 => Prog.nop r
  | m + 1 => .coin b ⨾ (.prim (.snocHead r b) ⨾ (.prim (.clear b) ⨾ coinsL r b m))

theorem law_coin' (i : Fin k) (s : Store k) :
    law (.coin i) s = (Probability.PMF.uniformOfFintype Bool).map fun b => Function.update s i [b] :=
  (XProg.law_prog _ _).symm.trans (XProg.law_coin i s)

/-- **The law of `coinsL`**: `m` uniform bits appended to `r`. -/
theorem law_coinsL {r b : Fin k} (hrb : r ≠ b) : ∀ (m : ℕ) (s : Store k), s b = [] →
    law (coinsL r b m) s =
      (BitString.uniformList m).map fun w => Function.update s r (s r ++ w)
  | 0, s, _ => by
    rw [coinsL, law_eq_run_of_coinFree (Prog.nop r) rfl, run_nop, BitString.uniformList_zero, PMF.pure_map]
    simp [Function.update_eq_self]
  | m + 1, s, hb => by
    rw [coinsL, law_seq, law_coin', PMF.bind_map, BitString.uniformList_succ, PMF.map_bind]
    congr 1
    funext x
    simp only [Function.comp_apply]
    rw [law_seq, law_prim, PMF.pure_bind, law_seq, law_prim, PMF.pure_bind]
    have hb' : (Prim.apply (.clear b) (Prim.apply (.snocHead r b)
        (Function.update s b [x]))) b = [] := by simp [Prim.apply]
    rw [law_coinsL hrb m _ hb', PMF.map_comp]
    congr 1
    funext w
    simp only [Function.comp_apply, Prim.apply]
    funext t
    simp only [Function.update_apply]
    by_cases ht : t = r
    · subst ht; simp [hrb]
    · by_cases htb : t = b
      · subst htb; simp [ht, hb]
      · simp [ht, htb]

theorem lf_coinsL (r b : Fin k) : ∀ m, (coinsL r b m).LoopFree
  | 0 => by simp [coinsL, Prog.nop, Prog.LoopFree]
  | m + 1 => ⟨trivial, trivial, trivial, lf_coinsL r b m⟩

theorem pcount_coinsL (r b : Fin k) : ∀ m, pcount (coinsL r b m) = 3 * m + 1
  | 0 => by simp [coinsL, pcount, Prog.nop]
  | m + 1 => by simp only [coinsL, pcount, pcount_coinsL r b m]; ring

/-! ### Parsing a framed input -/

/-- Append `ws[i]` to the tape `as[i]`, in order. -/
def updApp (s : Store k) : List (Fin k) → List (List Bool) → Store k
  | a :: as, w :: ws => updApp (Function.update s a (s a ++ w)) as ws
  | _, _ => s

/-- **The parsed store**: the blank store with `ins[i] := ws[i]`. -/
def ld (ins : List (Fin k)) (ws : List (List Bool)) : Store k := updApp (fun _ => []) ins ws

theorem updApp_update {y : Fin k} (v : List Bool) : ∀ (as : List (Fin k)) (ws : List (List Bool))
    (s : Store k), y ∉ as →
    updApp (Function.update s y v) as ws = Function.update (updApp s as ws) y v
  | [], _, s, _ => by simp [updApp]
  | _ :: _, [], s, _ => by simp [updApp]
  | a :: as, w :: ws, s, hy => by
    have hya : y ≠ a := fun h => hy (h ▸ List.mem_cons_self ..)
    simp only [updApp]
    rw [Function.update_of_ne hya.symm, Function.update_comm hya,
      updApp_update v as ws _ (fun h => hy (List.mem_cons_of_mem _ h))]

/-- Read the frames of `x` onto the tapes `as`, in order. -/
def rdL (x d : Fin k) (B : ℕ) : List (Fin k) → Prog k
  | [] => Prog.nop x
  | a :: as => rdN a x d B ⨾ rdL x d B as

theorem run_rdL {x d : Fin k} (hxd : x ≠ d) (B : ℕ) : ∀ (as : List (Fin k))
    (ws : List (List Bool)) (rest : List Bool) (s : Store k), as.length = ws.length →
    x ∉ as → d ∉ as → (∀ w ∈ ws, w.length < B) → s x = encodeTuple ws ++ rest → s d = [] →
    run (rdL x d B as) s = Function.update (updApp s as ws) x rest
  | [], [], rest, s, _, _, _, _, hx, _ => by
    simp only [rdL, run_nop, updApp, encodeTuple_nil, List.nil_append] at hx ⊢
    rw [← hx, Function.update_eq_self]
  | a :: as, w :: ws, rest, s, hl, hx, hd, hB, hsx, hsd => by
    have hxa : a ≠ x := fun h => hx (h ▸ List.mem_cons_self ..)
    have hda : a ≠ d := fun h => hd (h ▸ List.mem_cons_self ..)
    rw [rdL, run_seq, run_rdN hxa hda hxd w (encodeTuple ws ++ rest) B s
      (by rw [hsx, encodeTuple_cons, List.append_assoc]) hsd (hB w (List.mem_cons_self ..))]
    rw [run_rdL hxd B as ws rest _ (by simpa using hl) (fun h => hx (List.mem_cons_of_mem _ h))
      (fun h => hd (List.mem_cons_of_mem _ h)) (fun v hv => hB v (List.mem_cons_of_mem _ hv))
      (by simp) (by simp [Function.update_apply, hxd.symm, hda.symm, hsd])]
    rw [updApp_update _ as ws _ (fun h => hx (List.mem_cons_of_mem _ h)), Function.update_idem]
    rfl

theorem lf_rdL (x d : Fin k) (B : ℕ) : ∀ as, (rdL x d B as).LoopFree
  | [] => by simp [rdL, Prog.nop, Prog.LoopFree]
  | a :: as => ⟨lf_rdN _ _ _ _, lf_rdL x d B as⟩

theorem cf_rdL (x d : Fin k) (B : ℕ) : ∀ as, (rdL x d B as).CoinFree
  | [] => rfl
  | a :: as => by
    have h1 := cf_rdN a x d B
    have h2 := cf_rdL x d B as
    simp only [Prog.CoinFree] at h1 h2 ⊢
    simp [rdL, Prog.coinFreeB, h1, h2]

theorem pcount_rdL (x d : Fin k) (B : ℕ) : ∀ as, pcount (rdL x d B as) = as.length * (8 * B + 2) + 1
  | [] => by simp [rdL, pcount, Prog.nop]
  | a :: as => by simp only [rdL, pcount, pcount_rdN, pcount_rdL x d B as, List.length_cons]; ring

/-! ### The glue machines -/

/-- The tapes reserved by the glue machines. -/
def Reserved (ins : List (Fin 42)) : Prop :=
  ins.Nodup ∧ (0 : Fin 42) ∉ ins ∧ (37 : Fin 42) ∉ ins ∧ (38 : Fin 42) ∉ ins ∧ (39 : Fin 42) ∉ ins

/-- **The deterministic glue program**: parse `encodeTuple ws` onto `ins`, then run the core. -/
def parseP (ins : List (Fin 42)) (Q : Prog 42) (B : ℕ) : Prog 42 := rdL 0 39 B ins ⨾ Q

theorem lf_parseP (ins : List (Fin 42)) {Q : Prog 42} (hlf : Q.LoopFree) (B : ℕ) :
    (parseP ins Q B).LoopFree := ⟨lf_rdL _ _ _ _, hlf⟩


/-- **The deterministic glue machine** on inputs at most `n` long. -/
noncomputable def parseM (ins : List (Fin 42)) (Q : Prog 42) (B n : ℕ) : Machine :=
  pM (parseP ins Q B) n

theorem blank_store_eq (x : List Bool) :
    Function.update (inputStore (0 : Fin 42) x) 0 [] = fun _ => [] := by
  funext j; simp only [Function.update_apply, inputStore]; split_ifs <;> rfl

theorem run_rdL_input (ins : List (Fin 42)) (hR : Reserved ins) (B : ℕ) (ws : List (List Bool))
    (hl : ins.length = ws.length) (hB : ∀ w ∈ ws, w.length < B) (s : Store 42)
    (hs0 : s 0 = encodeTuple ws) (hs39 : s 39 = []) (hsb : ∀ a ∈ ins, s a = [])
    (hrest : ∀ j, j ∉ ins → j ≠ 0 → s j = Function.update (fun _ => []) 38 (s 38) j) :
    run (rdL 0 39 B ins) s = Function.update (ld ins ws) 38 (s 38) := by
  obtain ⟨hnd, h0, -, h38, h39⟩ := hR
  rw [run_rdL (by decide) B ins ws [] s hl h0 h39 hB (by rw [hs0, List.append_nil]) hs39]
  have key : ∀ (as : List (Fin 42)) (vs : List (List Bool)) (t u : Store 42), as.Nodup →
      as.length = vs.length → (∀ a ∈ as, t a = u a) → (∀ j, j ∉ as → t j = u j) →
      updApp t as vs = updApp u as vs := by
    intro as vs t u _ _ h1 h2
    have : t = u := funext fun j => by by_cases hj : j ∈ as; exacts [h1 j hj, h2 j hj]
    rw [this]
  unfold ld
  rw [← updApp_update _ ins ws _ h38]
  rw [← updApp_update _ ins ws _ h0]
  congr 1
  funext j
  by_cases hj : j ∈ ins
  · have : j ≠ 0 := fun h => h0 (h ▸ hj)
    have : j ≠ 38 := fun h => h38 (h ▸ hj)
    rw [Function.update_of_ne ‹j ≠ 0›, Function.update_of_ne ‹j ≠ 38›, hsb j hj]
  · by_cases hj0 : j = 0
    · subst hj0; simp
    · rw [Function.update_of_ne hj0, hrest j hj hj0]

/-- **The law of the deterministic glue machine.** -/
theorem run_parseM (ins : List (Fin 42)) (hR : Reserved ins) (Q : Prog 42) (hlf : Q.LoopFree)
    (hcf : Q.CoinFree) (B n : ℕ) (ws : List (List Bool)) (hl : ins.length = ws.length)
    (hB : ∀ w ∈ ws, w.length < B) (hn : (encodeTuple ws).length ≤ n) :
    (parseM ins Q B n).run (encodeTuple ws) = PMF.pure (run Q (ld ins ws) 41) := by
  have hcf' : (parseP ins Q B).CoinFree := by
    have := cf_rdL (0 : Fin 42) 39 B ins
    simp only [Prog.CoinFree] at this hcf ⊢
    simp [parseP, Prog.coinFreeB, this, hcf]
  rw [parseM, run_pM _ (lf_parseP ins hlf B) hcf' n _ hn, parseP, run_seq]
  have hR' := hR
  obtain ⟨-, h0, -, h38, h39⟩ := hR'
  rw [run_rdL_input ins hR B ws hl hB _ (by simp [inputStore]) (by simp [inputStore])
    (fun a ha => by
      have : a ≠ 0 := fun h => h0 (h ▸ ha)
      simp [inputStore, this])
    (fun j _ hj0 => by
      rw [show inputStore (0 : Fin 42) (encodeTuple ws) j = [] by simp [inputStore, hj0]]
      by_cases h : j = 38
      · subst h; simp [inputStore]
      · simp [Function.update_apply, h])]
  have : Function.update (ld ins ws) 38 (inputStore (0 : Fin 42) (encodeTuple ws) 38) =
      ld ins ws := by
    rw [show inputStore (0 : Fin 42) (encodeTuple ws) 38 = [] by simp [inputStore]]
    apply Function.update_eq_self_iff.mpr
    unfold ld
    rw [show (fun _ : Fin 42 => ([] : List Bool)) = Function.update (fun _ => []) 38 [] by simp,
      updApp_update _ ins ws _ h38]
    simp
  rw [this]

/-- **The randomized glue program**: `m` coins onto tape `38`, parse, run the core. -/
def parseCP (ins : List (Fin 42)) (m : ℕ) (Q : Prog 42) (B : ℕ) : Prog 42 :=
  coinsL 38 37 m ⨾ (rdL 0 39 B ins ⨾ Q)

theorem lf_parseCP (ins : List (Fin 42)) (m : ℕ) {Q : Prog 42} (hlf : Q.LoopFree) (B : ℕ) :
    (parseCP ins m Q B).LoopFree := ⟨lf_coinsL _ _ _, lf_rdL _ _ _ _, hlf⟩

/-- **The randomized glue machine** on inputs at most `n` long. -/
noncomputable def parseCM (ins : List (Fin 42)) (m : ℕ) (Q : Prog 42) (B n : ℕ) : Machine :=
  pM (parseCP ins m Q B) n

/-- The law of `pM` for a loop-free program with coins. -/
theorem run_pM_law (P : Prog 42) (hlf : P.LoopFree) (n : ℕ) (x : List Bool) (hx : x.length ≤ n) :
    (pM P n).run x = (law P (inputStore 0 x)).map (fun s => s 41) := by
  rw [pM, Kit.run_machineC (.prog P) (wf_of_lf P hlf) 0 41 le_rfl x hx]
  rfl

/-- **The law of the randomized glue machine.** -/
theorem run_parseCM (ins : List (Fin 42)) (hR : Reserved ins) (m : ℕ) (Q : Prog 42)
    (hlf : Q.LoopFree) (hcf : Q.CoinFree) (B n : ℕ) (ws : List (List Bool))
    (hl : ins.length = ws.length) (hB : ∀ w ∈ ws, w.length < B) (hn : (encodeTuple ws).length ≤ n) :
    (parseCM ins m Q B n).run (encodeTuple ws) =
      (BitString.uniformList m).map (fun c => run Q (Function.update (ld ins ws) 38 c) 41) := by
  have hcf' : (rdL 0 39 B ins ⨾ Q).CoinFree := by
    have := cf_rdL (0 : Fin 42) 39 B ins
    simp only [Prog.CoinFree] at this hcf ⊢
    simp [Prog.coinFreeB, this, hcf]
  rw [parseCM, run_pM_law _ (lf_parseCP ins m hlf B) n _ hn, parseCP, law_seq,
    law_coinsL (by decide) m _ (by simp [inputStore])]
  rw [PMF.bind_map, PMF.map_bind]
  simp only [Function.comp_def]
  have hR' := hR
  obtain ⟨-, h0, h37, h38, h39⟩ := hR'
  rw [show (fun w => (law (rdL 0 39 B ins ⨾ Q) (Function.update (inputStore 0 (encodeTuple ws)) 38
      (inputStore (0 : Fin 42) (encodeTuple ws) 38 ++ w))).map (fun s => s 41)) =
      fun w => PMF.pure (run Q (Function.update (ld ins ws) 38 w) 41) from funext fun w => by
    rw [law_eq_run_of_coinFree _ hcf', PMF.pure_map, run_seq,
      run_rdL_input ins hR B ws hl hB _ (by simp [inputStore]) (by simp [inputStore])
        (fun a ha => by
          have e1 : a ≠ 0 := fun h => h0 (h ▸ ha)
          have e2 : a ≠ 38 := fun h => h38 (h ▸ ha)
          simp [inputStore, e1, e2])
        (fun j _ hj0 => by
          simp only [inputStore, Function.update_apply, if_neg hj0]; split_ifs <;> simp_all)]
    simp [inputStore]]
  rw [← PMF.bind_pure_comp]
  rfl

/-! ### Costs -/

theorem cost_parseM_le (ins : List (Fin 42)) {Q : Prog 42} (hlf : Q.LoopFree) (B n : ℕ) :
    (parseM ins Q B n).cost ≤ KM * (n + ins.length * (8 * B + 2) + pcount Q + 2) ^ 2 := by
  have h := cost_pM_le _ (lf_parseP ins hlf B) n
  have e : pcount (parseP ins Q B) = ins.length * (8 * B + 2) + 1 + pcount Q := by
    simp [parseP, pcount, pcount_rdL]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  ring_nf

theorem cost_parseCM_le (ins : List (Fin 42)) (m : ℕ) {Q : Prog 42} (hlf : Q.LoopFree) (B n : ℕ) :
    (parseCM ins m Q B n).cost ≤
      KM * (n + ins.length * (8 * B + 2) + 3 * m + pcount Q + 3) ^ 2 := by
  have h := cost_pM_le _ (lf_parseCP ins m hlf B) n
  have e : pcount (parseCP ins m Q B) = 3 * m + 1 + (ins.length * (8 * B + 2) + 1 + pcount Q) := by
    simp [parseCP, pcount, pcount_rdL, pcount_coinsL]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  ring_nf

/-! ### Framing several tapes: the whole store -/

/-- Blank the tapes `as`. -/
def clrL (s : Store 42) : List (Fin 42) → Store 42
  | [] => s
  | a :: as => clrL (Function.update s a []) as

theorem clrL_update {o : Fin 42} (v : List Bool) : ∀ (as : List (Fin 42)) (s : Store 42), o ∉ as →
    clrL (Function.update s o v) as = Function.update (clrL s as) o v
  | [], s, _ => rfl
  | a :: as, s, ho => by
    have hoa : o ≠ a := fun h => ho (h ▸ List.mem_cons_self ..)
    simp only [clrL]
    rw [Function.update_comm hoa, clrL_update v as _ (fun h => ho (List.mem_cons_of_mem _ h))]

theorem clrL_apply_of_not_mem {j : Fin 42} : ∀ (as : List (Fin 42)) (s : Store 42), j ∉ as →
    clrL s as j = s j
  | [], s, _ => rfl
  | a :: as, s, hj => by
    have hja : j ≠ a := fun h => hj (h ▸ List.mem_cons_self ..)
    rw [clrL, clrL_apply_of_not_mem as _ (fun h => hj (List.mem_cons_of_mem _ h)),
      Function.update_of_ne hja]

/-- **`frmL` on the whole store**: the listed tapes are consumed, their frames appended to `o`. -/
theorem run_frmL_full (o : Fin 42) (n : ℕ) : ∀ (as : List (Fin 42)) (s : Store 42),
    as.Nodup → o ∉ as → (∀ a ∈ as, (s a).length ≤ n) →
    run (frmL o n as) s = Function.update (clrL s as) o (s o ++ encodeTuple (as.map s))
  | [], s, _, _, _ => by simp [frmL, clrL, encodeTuple_nil, Function.update_eq_self]
  | a :: as, s, hnd, ho, hl => by
    have hoa : o ≠ a := fun h => ho (h ▸ List.mem_cons_self ..)
    have ha : a ∉ as := (List.nodup_cons.mp hnd).1
    have ho' : o ∉ as := fun h => ho (List.mem_cons_of_mem _ h)
    rw [frmL, run_seq, run_frmN hoa n s (hl a (List.mem_cons_self ..))]
    have hm : as.map (Function.update (Function.update s o (s o ++ MultiTapeTM.frame (s a))) a []) =
        as.map s := by
      apply List.map_congr_left
      intro b hb
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      have hbo : b ≠ o := fun h => ho' (h ▸ hb)
      simp [Function.update_apply, hba, hbo]
    rw [run_frmL_full o n as _ (List.nodup_cons.mp hnd).2 ho' (fun b hb => by
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      have hbo : b ≠ o := fun h => ho' (h ▸ hb)
      simp [Function.update_apply, hba, hbo]; exact hl b (List.mem_cons_of_mem _ hb)), hm]
    rw [Function.update_comm hoa, clrL_update _ as _ ho', Function.update_idem]
    simp only [Function.update_of_ne hoa, Function.update_self, List.map_cons,
      encodeTuple_cons, List.append_assoc, clrL]

end Foundations.GlueP
