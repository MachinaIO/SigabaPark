import Definitions.Def_Foundations_MerkleTree_LoopSize
import Definitions.Def_Foundations_MerkleTree_WrapperT

/-!
# An explicit post-processing machine for the collision finder of Theorem 8.8

Boneh–Shoup (v0.6), Theorem 8.8 (p. 324). `Def_Foundations_MerkleTree_WrapperT` reduces the
security of the Merkle tree scheme to a post-processing machine `Q` meeting the bounded interface
`PostSpecB`: on `encodeTuple [out, Λ]` with `|out| ≤ outBound q`, `Q` outputs `post q (f Λ) out`
(decode `(y, 1^i, x, π, x', π')`, recompute both climbs, return the topmost pair of distinct hash
inputs). This file builds such a `Q` explicitly over the hash machine `Mh` of `implh`:

  `postML Mh T = onFirst decM1 ; rdM1 ; loopQ Mh T ; fin2M`

1. `decM1 = fixM (outBound q) tab1 []` under `Carry.onFirst` (`Λ` carried along): a fixed table
   on the at most `outBound q` bits of `out`. If `out` is well formed (`pData`), it writes the
   queue `x :: ss ++ x' :: ss'`, the hash program `opsC j d ++ opsC j d` (`j = i − 1`, two climbs,
   `Def_Foundations_MerkleTree_Stack`) and the flag `[true]`; otherwise the same with dummy items
   and siblings of the right lengths (`dItem`, `dSibs`), `j = 0` and the flag `[false]`, so the
   loop always runs `2(d + 1)` rounds.
2. `rdM1` (the compiled tape program `rd1`): `frame tab ++ frame Λ ↦ frame Λ ++ frame Λ ++ tab`,
   the input `x0W` of the loop machine.
3. `loopQ Mh T = loopM Mh pw_h …` (`Def_Foundations_MerkleTree_LoopMachine`), `2(d+1) + 1` rounds:
   by `run_loopM_bnd` (`Def_Foundations_MerkleTree_LoopSize`) and `exec_opsC` twice it outputs
   `encodeTuple [flag, ⟨S⟩, ⟨ri⟩, ⟨ro⟩]` with `ri` the inputs of `h` along the two climbs.
4. `fin2M = fixM (fin2B q) fin2 []`: a fixed table on the output of the loop (at most
   `fin2B q` bits, independent of `Λ`): if the flag is set, `lastDiff` of the two halves of `ri`,
   i.e. `extract`, else the empty word.

## Main results

* `run_postML`: the output law, for `|out| ≤ outBound q`, `|Λ| ≤ T`, `Mh` computing `F` with
  `t`-bit outputs on the accepted inputs;
* **`postSpecB_postQL`**: `postQL q k implh` meets `PostSpecB q k implh f` whenever `implh`
  computes `f` (`CompressesBy`), is well defined and `t > 0`; `deterministic_postQL`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MerkleTree.MTQ

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MerkleDamgard.MDL Foundations.MerkleTree.MTS
  Foundations.MerkleTree.MTL Foundations.Glue

variable (q : Params) (k : ℕ)

/-! ### The decoded output of the adversary -/

open Classical in
/-- The data of a well-formed output: `(i − 1, x, x', ss, ss')`. -/
noncomputable def pData (out : List Bool) :
    Option (ℕ × List Bool × List Bool × List (List Bool) × List (List Bool)) :=
  match decodeArgs 6 out with
  | some [y, iw, x, π, x', π'] =>
    match decodeArgs q.depth π, decodeArgs q.depth π' with
    | some ss, some ss' =>
      if WellFormed q y iw x x' ss ss' then some (iw.length - 1, x, x', ss, ss') else none
    | _, _ => none
  | _ => none

theorem post_eq (g : List Bool → List Bool) (out : List Bool) :
    post q g out = match pData q out with
      | some (j, x, x', ss, ss') =>
        (match extract g j x x' ss ss' with
          | some (u, v) => encodeTuple [u, v]
          | none => [])
      | none => [] := by
  unfold post pData
  rcases decodeArgs 6 out with _ | _ | ⟨y, _ | ⟨iw, _ | ⟨x, _ | ⟨π, _ | ⟨x', _ | ⟨π', _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
  all_goals try rfl
  dsimp only
  rcases decodeArgs q.depth π with _ | ss <;> rcases decodeArgs q.depth π' with _ | ss' <;> try rfl
  dsimp only
  split_ifs <;> rfl

/-- The shape of the data: items of `a` bits, `d` siblings of `t` bits each. -/
def GoodD (p : ℕ × List Bool × List Bool × List (List Bool) × List (List Bool)) : Prop :=
  p.2.1.length = q.itemLen ∧ p.2.2.1.length = q.itemLen ∧ p.2.2.2.1.length = q.depth ∧
    p.2.2.2.2.length = q.depth ∧ (∀ s ∈ p.2.2.2.1, s.length = q.digestLen) ∧
    ∀ s ∈ p.2.2.2.2, s.length = q.digestLen

theorem pData_good (out : List Bool) (p : ℕ × List Bool × List Bool × List (List Bool) ×
    List (List Bool)) (h : pData q out = some p) : GoodD q p := by
  unfold pData at h
  split at h
  · split at h
    · next ss ss' hss hss' =>
      split_ifs at h with hw
      rw [Option.some.injEq] at h
      subst h
      obtain ⟨-, -, hx, hx', hs, hs'⟩ := hw
      exact ⟨hx, hx', (length_of_decodeArgs hss).1, (length_of_decodeArgs hss').1, hs, hs'⟩
    · simp at h
  · simp at h

/-- A dummy item. -/
def dItem : List Bool := List.replicate q.itemLen false

/-- Dummy siblings. -/
def dSibs : List (List Bool) := List.replicate q.depth (List.replicate q.digestLen false)

/-- The data written by the table (dummy data if the output is not well formed). -/
noncomputable def qd (out : List Bool) :
    ℕ × List Bool × List Bool × List (List Bool) × List (List Bool) :=
  (pData q out).getD (0, dItem q, dItem q, dSibs q, dSibs q)

theorem qd_good (out : List Bool) : GoodD q (qd q out) := by
  unfold qd
  rcases h : pData q out with _ | p
  · show GoodD q (0, dItem q, dItem q, dSibs q, dSibs q)
    refine ⟨by simp [dItem], by simp [dItem], by simp [dSibs], by simp [dSibs], ?_, ?_⟩ <;>
      intro s hs <;> simp only [dSibs, List.mem_replicate] at hs <;> rw [hs.2] <;> simp
  · exact pData_good q out p h

/-- The queue of the loop: `x :: ss ++ x' :: ss'`. -/
def Qof (p : ℕ × List Bool × List Bool × List (List Bool) × List (List Bool)) : List (List Bool) :=
  p.2.1 :: p.2.2.2.1 ++ p.2.2.1 :: p.2.2.2.2

/-- The hash program of the loop: the two climbs. -/
def opsOf (p : ℕ × List Bool × List Bool × List (List Bool) × List (List Bool)) : List Op :=
  opsC p.1 q.depth ++ opsC p.1 q.depth

/-- The number of rounds with a hash call. -/
def nOps : ℕ := 2 * (q.depth + 1)

/-- The bound on the words of the loop. -/
def wmQ : ℕ := q.itemLen + 2 * q.digestLen

theorem length_Qof (p : ℕ × List Bool × List Bool × List (List Bool) × List (List Bool))
    (h : GoodD q p) : (Qof p).length = nOps q := by
  obtain ⟨-, -, h3, h4, -, -⟩ := h
  simp [Qof, nOps, h3, h4]; ring

theorem length_opsOf (p : ℕ × List Bool × List Bool × List (List Bool) × List (List Bool)) :
    (opsOf q p).length = nOps q := by
  simp [opsOf, opsC, length_opsS, nOps]; ring

theorem bnd_Qof (p : ℕ × List Bool × List Bool × List (List Bool) × List (List Bool))
    (h : GoodD q p) : ∀ v ∈ Qof p, v.length ≤ wmQ q := by
  obtain ⟨h1, h2, -, -, h5, h6⟩ := h
  intro v hv
  simp only [Qof, List.cons_append, List.mem_cons, List.mem_append] at hv
  unfold wmQ
  rcases hv with hv | hv | hv | hv
  · rw [hv, h1]; omega
  · rw [h5 v hv]; omega
  · rw [hv, h2]; omega
  · rw [h6 v hv]; omega

theorem length_climbInputs (g : List Bool → List Bool) (j : ℕ) :
    ∀ (ss : List (List Bool)) (l : ℕ) (z : List Bool), (climbInputs g j l z ss).length = ss.length
  | [], _, _ => rfl
  | s :: ss, l, z => by simp [climbInputs, length_climbInputs g j ss]

/-- **The interpreter on the two climbs.** -/
theorem exec_two (g : List Bool → List Bool)
    (hf : ∀ w : List Bool, (w.length = q.itemLen ∨ w.length = 2 * q.digestLen) →
      (g w).length = q.digestLen)
    (p : ℕ × List Bool × List Bool × List (List Bool) × List (List Bool)) (h : GoodD q p) :
    ∃ Sf ro, exec g (okL q.itemLen q.digestLen) (opsOf q p) (Qof p) [] [] [] =
      some ([], Sf, (p.2.1 :: climbInputs g p.1 0 (g p.2.1) p.2.2.2.1) ++
        (p.2.2.1 :: climbInputs g p.1 0 (g p.2.2.1) p.2.2.2.2), ro) := by
  obtain ⟨hx, hx', hs, hs', hst, hst'⟩ := h
  have e : opsOf q p = opsC p.1 p.2.2.2.1.length ++ (opsC p.1 p.2.2.2.2.length ++ []) := by
    simp [opsOf, hs, hs']
  have e2 : Qof p = p.2.1 :: p.2.2.2.1 ++ (p.2.2.1 :: p.2.2.2.2 ++ []) := by simp [Qof]
  rw [e, e2, exec_opsC g q.itemLen q.digestLen hf _ _ _ _ _ _ _ _ hx hst,
    exec_opsC g q.itemLen q.digestLen hf _ _ _ _ _ _ _ _ hx' hst']
  exact ⟨_, _, rfl⟩

/-! ### The tables -/

/-- **The first table**: `encodeTuple [⟨Q₀⟩, [], opsW ops, flag]`. -/
noncomputable def tab1 (out : List Bool) : List Bool :=
  encodeTuple [encodeTuple (Qof (qd q out)), [], opsW (opsOf q (qd q out)),
    [(pData q out).isSome]]

/-- The bound on the first table. -/
def tabB : ℕ := 2 * (nOps q * (2 * wmQ q + 1)) + 1 + 1 + (2 * (2 * nOps q) + 1) + 3

theorem length_tab1_le (out : List Bool) : (tab1 q out).length ≤ tabB q := by
  have h1 := length_encodeTuple_le' (wmQ q) (nOps q) _ (bnd_Qof q _ (qd_good q out))
    (le_of_eq (length_Qof q _ (qd_good q out)))
  have h2 := length_opsW (opsOf q (qd q out))
  rw [length_opsOf] at h2
  unfold tab1 tabB
  simp only [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.length_append, Prog.length_frame,
    List.length_nil, List.length_singleton]
  omega

/-- **The final table**: from `encodeTuple [flag, ⟨S⟩, ⟨ri⟩, ⟨ro⟩]`, the topmost pair of distinct
inputs of the two halves of `ri` if the flag is set, the empty word otherwise. -/
noncomputable def fin2 (w : List Bool) : List Bool :=
  match decodeArgs 4 w with
  | some [aux, _, riw, _] =>
    match decodeArgs (nOps q) riw with
    | some ri =>
      if aux = [true] then
        match lastDiff (ri.take (q.depth + 1)) (ri.drop (q.depth + 1)) with
        | some (u, v) => encodeTuple [u, v]
        | none => []
      else []
    | none => []
  | _ => []

theorem fin2_eq (aux Sw row : List Bool) (ri : List (List Bool)) (hri : ri.length = nOps q) :
    fin2 q (encodeTuple [aux, Sw, encodeTuple ri, row]) =
      if aux = [true] then
        (match lastDiff (ri.take (q.depth + 1)) (ri.drop (q.depth + 1)) with
          | some (u, v) => encodeTuple [u, v]
          | none => [])
      else [] := by
  have h4 := decodeArgs_encodeTuple [aux, Sw, encodeTuple ri, row]
  have h2 := decodeArgs_encodeTuple ri
  rw [hri] at h2
  simp only [List.length_cons, List.length_nil] at h4
  unfold fin2
  rw [h4]
  simp only
  rw [h2]

/-- The bound on the output of the loop. -/
def fin2B : ℕ := outB 1 (wmQ q) (nOps q)

/-! ### The reorder -/

theorem a9_1 {x w g l p a t o h y c b : List Bool} :
    Prog.run (XProg.flat (appR 9 1 (by decide))) (cs2 x w g l p a t o h y c b) =
      cs2 x w g l p a t (o ++ w) h y c b := by
  simp only [appR, XProg.flat, Function.Embedding.coeFn_mk]
  rw [MLoop.run_map_appP (by decide)]; funext i; fin_cases i <;> rfl

/-- **The reorder**: `frame tab ++ frame Λ ↦ frame Λ ++ frame Λ ++ tab`. -/
def rd1 : XProg 17 :=
  .seq (unfrX 0 1 (by decide)) <| .seq (unfrX 0 3 (by decide)) <|
  .seq (appFr 9 3 (by decide)) <| .seq (appFr 9 3 (by decide)) (appR 9 1 (by decide))

theorem run_rd1 (tab l : List Bool) :
    Prog.run (XProg.flat rd1) (inputStore 0 (MultiTapeTM.frame tab ++ MultiTapeTM.frame l)) 9 =
      MultiTapeTM.frame l ++ MultiTapeTM.frame l ++ tab := by
  simp only [rd1, XProg.flat, Prog.run_seq]
  rw [inputStore_eq, cs_unfr01, show MultiTapeTM.frame l = MultiTapeTM.frame l ++ [] by simp,
    cs_unfr03, cs_appFr 9 3 _ (by decide) (by decide), upd9,
    cs_appFr 9 3 _ (by decide) (by decide), upd9, a9_1]
  simp [cs2]

theorem wf_rd1 : rd1.WF := by
  simp [XProg.WF, rd1, appR, unfrX, appFr, Prog.WF, Prog.wf_unfrP, Prog.wf_frP, MLoop.wf_appP]

theorem coinFree_rd1 : rd1.CoinFree := by
  have h8 := Prog.coinFree_unfrP
  have h9 := Prog.coinFree_frP
  have h10 := MLoop.coinFree_appP
  simp only [Prog.CoinFree] at h8 h9 h10
  simp [XProg.CoinFree, rd1, unfrX, appFr, appR, XProg.coinFreeB, Prog.coinFreeB, h8, h9, h10]

theorem p2_rd1 : ∃ A B, P2 rd1 A B := by
  obtain ⟨A, B, hA⟩ := p2_appFr
  have hU := p2_unfrX
  exact ⟨_, _, (hU 0 1 (by decide)).seq ((hU 0 3 (by decide)).seq ((hA 9 3 (by decide)).seq
    ((hA 9 3 (by decide)).seq (p2_appR 9 1 (by decide)))))⟩

theorem x0W_eq (l aux u0 : List Bool) (Q0 : List (List Bool)) (ops : List Op) :
    x0W l aux u0 Q0 ops = MultiTapeTM.frame u0 ++ MultiTapeTM.frame l ++
      encodeTuple [encodeTuple Q0, [], opsW ops, aux] := by
  simp [x0W, Prog.encodeTuple_cons]

/-! ### The machines -/

/-- The first table as a machine. -/
noncomputable def decM1 : Machine := fixM (outBound q) (tab1 q) []

/-- The final table as a machine. -/
noncomputable def fin2M : Machine := fixM (fin2B q) (fin2 q) []

/-- The bound on the inputs of `onFirst decM1`. -/
def n1B (T : ℕ) : ℕ := 2 * outBound q + 2 * T + 2

/-- The bound on the inputs of the reorder. -/
def rdB1 (T : ℕ) : ℕ := 2 * tabB q + 2 * T + 2

/-- The reorder machine. -/
noncomputable def rdM1 (T : ℕ) : Machine := XProg.toMachineT rd1 0 9 (rdB1 q T)

/-- The bound on the state words of the loop, without the `6 |Λ|` term. -/
def stBQ : ℕ := stB (hPw q k).length 1 (wmQ q) (nOps q) (nOps q) (nOps q + 1) (nOps q) (nOps q)

/-- The bound on the input of the loop. -/
def xB (T : ℕ) : ℕ := 4 * T + 2 + tabB q

/-- The bound on the inputs of the glue of the loop. -/
def nRB (T H : ℕ) : ℕ := 2 * H + 1 + (stBQ q k + 6 * T) + xB q T

/-- The bound on the input of the final program of the loop. -/
def nQB (T : ℕ) : ℕ := stBQ q k + 6 * T

/-- **The loop machine of the two climbs.** -/
noncomputable def loopQ (Mh : Machine) (T : ℕ) : Machine :=
  loopM Mh (hPw q k) (nRB q k T Mh.time) (nQB q k T) (xB q T) (nOps q + 1)

/-- **The explicit post-processing** over the hash machine `Mh`, for system parameters of at most
`T` bits. -/
noncomputable def postML (Mh : Machine) (T : ℕ) : Machine :=
  (Carry.onFirst (decM1 q) (n1B q T)).andThenLin
    ((rdM1 q T).andThenLin ((loopQ q k Mh T).andThenLin (fin2M q)))

/-- The post-processing of a hash implementation. -/
noncomputable def postQL (implh : Impl CRHash.sig) : Machine :=
  postML q k (implh.machine CRHash.Alg.hash) (MerkleDamgard.setupTime implh)

theorem deterministic_postML (Mh : Machine) (hMh : Mh.Deterministic) (T : ℕ) :
    (postML q k Mh T).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst _ (deterministic_fixM _ _ _) _)
    (Carry.deterministic_andThenLin _ _
      (XProg.deterministic_toMachineT _ coinFree_rd1 _ _ _)
      (Carry.deterministic_andThenLin _ _ (deterministic_loopM _ hMh _ _ _ _ _)
        (deterministic_fixM _ _ _)))

theorem deterministic_postQL (implh : Impl CRHash.sig) : (postQL q k implh).Deterministic :=
  deterministic_postML q k _ (implh.deterministic CRHash.Alg.hash rfl) _

/-! ### The output law -/

section Law

variable (Mh : Machine) (F : List Bool → List Bool) (l : List Bool) (T : ℕ)
  (hF : ∀ z, okL q.itemLen q.digestLen z = true →
    ∀ w ∈ (Mh.run (encodeTuple [hPw q k, l, z])).support, w = MultiTapeTM.frame (F z))
  (hFl : ∀ z, okL q.itemLen q.digestLen z = true → (F z).length = q.digestLen)
  (hl : l.length ≤ T)

include hF hFl hl in
/-- **The loop and the final table** on the data `p` with the flag `b`. -/
theorem run_core (p : ℕ × List Bool × List Bool × List (List Bool) × List (List Bool))
    (hp : GoodD q p) (b : Bool) :
    ((loopQ q k Mh T).andThenLin (fin2M q)).run
      (x0W l [b] l (Qof p) (opsOf q p)) =
      PMF.pure (if b then
        (match extract F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 with
          | some (u, v) => encodeTuple [u, v]
          | none => [])
      else []) := by
  have hf : ∀ w : List Bool, (w.length = q.itemLen ∨ w.length = 2 * q.digestLen) →
      (F w).length = q.digestLen := fun w hw => hFl w (by simp [okL, hw])
  obtain ⟨Sf, ro, hex⟩ := exec_two q F hf p hp
  have hwa : q.itemLen ≤ wmQ q := by unfold wmQ; omega
  have hwt : 2 * q.digestLen ≤ wmQ q := by unfold wmQ; omega
  have hFl' : ∀ z, okL q.itemLen q.digestLen z = true → (F z).length ≤ wmQ q := by
    intro z hz; rw [hFl z hz]; unfold wmQ; omega
  have hQ0 := bnd_Qof q p hp
  have hQl := length_Qof q p hp
  have hol := length_opsOf q p
  have hst : stB0 (wmQ q) (hPw q k) l [b] (Qof p) (opsOf q p) = stBQ q k + 6 * l.length := by
    simp only [stB0, stBQ, hQl, hol, List.length_singleton]
  have hx := length_tab1_le q
  have hxl : (x0W l [b] l (Qof p) (opsOf q p)).length ≤ xB q T := by
    have h1 := length_encodeTuple_le' (wmQ q) (nOps q) _ hQ0 (le_of_eq hQl)
    have h2 := length_opsW (opsOf q p)
    rw [hol] at h2
    rw [x0W_eq]
    simp only [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.length_append, Prog.length_frame,
      List.length_nil, List.length_singleton, xB, tabB]
    omega
  have hri : ((p.2.1 :: climbInputs F p.1 0 (F p.2.1) p.2.2.2.1) ++
      (p.2.2.1 :: climbInputs F p.1 0 (F p.2.2.1) p.2.2.2.2)).length = nOps q := by
    obtain ⟨-, -, h3, h4, -, -⟩ := hp
    simp [length_climbInputs, h3, h4, nOps]; ring
  have hout := length_out_le F q.itemLen q.digestLen (wmQ q) [b] (Qof p) (opsOf q p) _ _ _ _ hex
    hwa hwt hFl' hQ0
  rw [hol, List.length_singleton] at hout
  rw [Machine.run_andThenLin, loopQ, ← hol,
    run_loopM_bnd Mh F q.itemLen q.digestLen (wmQ q) (hPw q k) l [b] l (Qof p) (opsOf q p)
      _ _ _ _ _ _ _ hex hF hwa hwt hFl' hQ0 hxl
      (by rw [hst, nRB]; omega) (by rw [hst, nQB]; omega),
    PMF.pure_bind, fin2M, run_fixM_of_le (L := fin2B q) _ _ hout, fin2_eq q _ _ _ _ hri]
  congr 1
  cases b
  · simp
  · obtain ⟨-, -, h3, -, -, -⟩ := hp
    have hlen : (p.2.1 :: climbInputs F p.1 0 (F p.2.1) p.2.2.2.1).length = q.depth + 1 := by
      simp [length_climbInputs, h3]
    simp only [ite_true]
    rw [List.take_left' hlen, List.drop_left' hlen]
    rfl

include hF hFl hl in
/-- **The output law of the explicit post-processing.** -/
theorem run_postML (out : List Bool) (hout : out.length ≤ outBound q) :
    (postML q k Mh T).run (encodeTuple [out, l]) = PMF.pure (post q F out) := by
  have ht := length_tab1_le q out
  rw [postML, Machine.run_andThenLin, Prog.encodeTuple_cons,
    Carry.run_onFirst _ _ _ _ (by
      simp only [List.length_append, Prog.length_frame, Prog.encodeTuple_single, n1B]; omega),
    decM1, run_fixM_of_le _ _ hout, PMF.pure_map, PMF.pure_bind, Machine.run_andThenLin,
    Prog.encodeTuple_single, rdM1, run_toMachineT_pure wf_rd1 coinFree_rd1 _ _ (by
      simp only [List.length_append, Prog.length_frame, rdB1]; omega),
    run_rd1, PMF.pure_bind]
  have e : MultiTapeTM.frame l ++ MultiTapeTM.frame l ++ tab1 q out =
      x0W l [(pData q out).isSome] l (Qof (qd q out)) (opsOf q (qd q out)) := by
    rw [x0W_eq]; rfl
  rw [e, run_core q k Mh F l T hF hFl hl _ (qd_good q out), post_eq]
  congr 1
  unfold qd
  rcases pData q out with _ | ⟨j, x, x', ss, ss'⟩ <;> rfl

end Law

/-! ### The interface -/

private theorem prob_pure_len (a : List Bool) (n : ℕ) :
    prob (PMF.pure a) (fun h => h.length = n) = if a.length = n then 1 else 0 := by
  unfold prob
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases ha : a.length = n <;> simp [ha]

/-- A well-defined hash implementation computing `f` has `t`-bit outputs. -/
theorem length_f_of_wd (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (hc : CompressesBy q k implh f) (hwd : CRHash.WellDefined (hParams q k) implh) :
    ∀ Λ ∈ (CRHash.setup (hParams q k) implh).support, ∀ x : List Bool,
      (x.length = q.itemLen ∨ x.length = 2 * q.digestLen) →
        (f Λ x).length = q.digestLen := by
  intro Λ hΛ x hx
  have h := hwd Λ x hΛ (by
    rcases hx with hx | hx <;> simp [CRHash.IsMsg, HasLen, hParams, hx])
  rw [hc Λ hΛ x hx, prob_pure_len] at h
  by_contra hne
  rw [ite_eq_right (by simpa [hParams] using hne)] at h
  norm_num at h

/-- The hash machine of an implementation computing `f` outputs `frame (f Λ z)`. -/
theorem hF_of (ht : 0 < q.digestLen) (implh : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool) (hc : CompressesBy q k implh f)
    (hwd : CRHash.WellDefined (hParams q k) implh) (Λ : List Bool)
    (hΛ : Λ ∈ (CRHash.setup (hParams q k) implh).support) :
    ∀ z, okL q.itemLen q.digestLen z = true →
      ∀ w ∈ ((implh.machine CRHash.Alg.hash).run (encodeTuple [hPw q k, Λ, z])).support,
        w = MultiTapeTM.frame (f Λ z) := by
  intro z hz w hw
  have hz' : z.length = q.itemLen ∨ z.length = 2 * q.digestLen := by simpa [okL] using hz
  have h := hc Λ hΛ z hz'
  simp only [CRHash.hash, out1, Impl.run, PMF.map_comp, MerkleDamgard.crhash_outputs_length] at h
  have hmem : (Function.comp (fun out => out.getD 0 []) (decodeTuple 1)) w ∈
      (PMF.pure (f Λ z)).support := by
    rw [← h]; exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
  rw [PMF.support_pure, Set.mem_singleton_iff] at hmem
  refine eq_frame_of_decode w _ hmem ?_
  intro h0
  have := length_f_of_wd q k implh f hc hwd Λ hΛ z hz'
  rw [h0] at this; simp at this; omega

/-- **The explicit post-processing meets the bounded interface.** -/
theorem postSpecB_postQL (ht : 0 < q.digestLen) (implh : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool) (hc : CompressesBy q k implh f)
    (hwd : CRHash.WellDefined (hParams q k) implh) :
    PostSpecB q k implh f (postQL q k implh) := by
  intro Λ hΛ out hout
  exact run_postML q k _ (f Λ) Λ _ (hF_of q k ht implh f hc hwd Λ hΛ)
    (fun z hz => length_f_of_wd q k implh f hc hwd Λ hΛ z (by simpa [okL] using hz))
    (MerkleDamgard.length_le_of_mem_setup _ implh Λ hΛ) out hout

end Foundations.MerkleTree.MTQ
